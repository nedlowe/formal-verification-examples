# Walkthrough: verify payment capture and refund logic with Blood

## 1. Build on Part 1

[Part 1](../blood-payment-protocol/TUTORIAL.md) asked whether a payment
protocol is safe when a successful capture is followed by a lost reply.

The provider deduplicated requests with a stable key. We model-checked that
protocol and proved that every reachable state obeyed its safety invariants.

Now suppose the provider supports **partial captures and partial refunds**.
For instance, a merchant might capture £60 and £40 separately against a £100
authorization, then refund £20. That leaves £80 outstanding.

We need to know more than whether the workflow is safe. Does the code that
actually updates the accounting records obey our business specification?

This time there will deliberately be two implementations of the rules:

- [`spec.blood`](spec.blood): a small reference model that uses the sum of
  accepted transaction records as its mathematical source of truth.
- [`processor.blood`](processor.blood): an incremental ledger that updates
  stored counters and records in place.

Neither calls the other's transition or decision functions. They share
request and response types and the authorization limit, not business
decision logic. The verifier will connect the two.

## 2. State the business rules

For one authorization, denote the authorized amount by A, the total amount
captured by C, the total amount refunded by R, and outstanding balance by B.

```text
0 ≤ R ≤ C ≤ A
B = C − R
```

Additional rules:

- An amount must be positive.
- No new capture may make C exceed A. A refund does not replenish
  the capture limit.
- No new refund may make R exceed C.
- Each accepted operation creates an immutable record for its idempotency
  key. A request using the same key and amount returns the original accepted
  amount, without moving any more money.
- A request using a previously successful key with a different amount is a
  conflict. Check this before applying the normal amount/limit rules.
- A business rejection doesn't affect accounting or reserve that key.

The example deliberately uses a small domain: A = 3 minor currency units,
two capture keys (A and B) and two refund keys (A and B). Operation kind is
part of the key's identity. Each request can ask for an amount of 0, 1, 2, 3
or 4 units; hence we also test zero and amounts larger than the authorization.
The £100 example is intuitive context, not the range covered by this proof.

## 3. Define the input and output types

The following excerpts are from the actual Blood sources.

```blood
@derive(Copy, Eq, Ord, Hash)
pub enum Kind { Capture, Refund }

@derive(Copy, Eq, Ord, Hash)
pub enum Key { A, B }

@derive(Copy, Eq, Ord, Hash)
pub struct Request {
    pub kind: Kind,
    pub key: Key,
    pub amount: u8,
}

@derive(Copy, Eq, Ord, Hash)
pub enum Reply {
    Accepted { amount: u8 },
    InvalidAmount,
    KeyConflict,
    ExceedsAvailable,
}
```

An operation can return a success or one of three business rejections. A
rejection is still a normal response to a legal API request: we must check
it, not silently remove that request from the state graph.

## 4. Write the mathematical specification

The model state has the following fields:

```blood
@derive(Copy, Eq, Ord, Hash)
pub struct State {
    pub capture_a: u8,
    pub capture_b: u8,
    pub refund_a: u8,
    pub refund_b: u8,
    pub captured: u8,
    pub refunded: u8,
    pub outstanding: i16,
}
```

The four accepted-key amounts are the source of truth. A zero means a key
hasn't been successfully used.

Why keep the other three fields if we could calculate them? For refinement we
want to require the processor's **actual stored counters** to match the
specification. An implementation that keeps accurate records but an
incorrect cached balance should fail.

Here is the reference decision function:

```blood
pub fn spec_reply(s: State, r: Request) -> Reply {
    let recorded = match (r.kind, r.key) {
        (Kind.Capture, Key.A) => s.capture_a,
        (Kind.Capture, Key.B) => s.capture_b,
        (Kind.Refund, Key.A) => s.refund_a,
        (Kind.Refund, Key.B) => s.refund_b,
    }
    if recorded != 0 {
        if recorded == r.amount { return .Accepted { amount: recorded } }
        return .KeyConflict
    }
    if r.amount == 0 { return .InvalidAmount }

    let c = s.capture_a.to_u16() + s.capture_b.to_u16()
    let f = s.refund_a.to_u16() + s.refund_b.to_u16()
    let n = r.amount.to_u16()
    let permitted = match r.kind {
        .Capture => c + n <= AUTHORIZED.to_u16(),
        .Refund => f + n <= c,
    }
    if permitted { .Accepted { amount: r.amount } } else { .ExceedsAvailable }
}
```

Notice that it decides whether to accept an operation by summing the records,
not by trusting the state's cached balances. The sums are widened before the
comparison.

The model's `spec_step` writes an accepted amount into the relevant key slot
(an accepted replay writes the same value again). It then recomputes the
totals:

```blood
next.captured = next.capture_a + next.capture_b
next.refunded = next.refund_a + next.refund_b
next.outstanding = next.captured.to_i16() - next.refunded.to_i16()
```

Rejected requests leave the records and totals unchanged.

## 5. Verify the specification itself

We have not yet looked at the processor. We first establish that the reference
model really satisfies its business rules. `PaymentSpec` implements
`verify.Model<State, Request>` as in Part 1.

The model offers every request at every reachable state:

```blood
fn actions(_m: Self, _s: State, mut out: Vec<Request>) {
    for kind in [Kind.Capture, Kind.Refund] {
        for key in [Key.A, Key.B] {
            for amount in [0u8, 1u8, 2u8, 3u8, 4u8] {
                out.push(Request { kind, key, amount })
            }
        }
    }
}
```

There are 2 × 2 × 5 = 20 possible requests per state, including invalid
ones, duplicates and conflicting reuse of a key.

In the `check` function the separate invariant predicates enforce the
capture and refund limits, balance equation, and agreement with key records.
For example:

```blood
if s.captured > AUTHORIZED {
    broken.push(verify.FailureId.invariant("payment", .Custom("over-capture")))
}
if s.refunded > s.captured {
    broken.push(verify.FailureId.invariant("payment", .Custom("over-refund")))
}
if s.outstanding < 0 || s.outstanding != s.captured.to_i16() - s.refunded.to_i16() {
    broken.push(verify.FailureId.invariant("payment", .Custom("balance-drift")))
}
```

The first executable test demands the full proof:

```blood
test "independent mathematical specification is safe" {
    let spec = verify.spec<PaymentSpec, State, Request>(PaymentSpec {})
    let report = spec.try_explore(.{ name: "payment-specification" })
    let assert .Proved { stats: .Graph { states, edges, .. } } = report.verdict
    assert states == 65
    assert edges == 1300
}
```

The Blood 0.0.28 verifier returned `.Proved`. Why 65 states? For a captured
total C, two nonnegative capture records can split it in C+1 ways.
The two refund records can sum to any value from 0 to C. Thus:

| Captured total | Capture splits | Refund-record possibilities | States |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 2 | 3 | 6 |
| 2 | 3 | 6 | 18 |
| 3 | 4 | 10 | 40 |
| **Total** | | | **65** |

Each state has 20 outgoing request-labelled edges, so there are 1,300
edges. This includes self-edges for rejected requests and accepted retries,
not just money-moving transitions. Arbitrarily many such retries are covered
within this finite graph.

## 6. Implement the processor independently

Now consider the source in [`processor.blood`](processor.blood).
Its `Ledger` keeps running totals and per-key records. Unlike the
reference, it decides whether a new refund fits by inspecting the stored
outstanding balance, and updates it arithmetically instead of resumming the
records:

```blood
if r.amount.to_i16() > ledger.balance {
    if mutation == Mutation.FalseSuccess { return .Accepted { amount: r.amount } }
    return .ExceedsAvailable
}
if r.key == Key.A { ledger.refund_a = r.amount }
else { ledger.refund_b = r.amount }
ledger.refunded += r.amount
ledger.balance -= r.amount.to_i16()
.Accepted { amount: r.amount }
```

The `Mutation.None` mode is the correct implementation. Mutation switches
are included solely to demonstrate the verifier detecting mistakes.

The duplicate checks occur before this fragment. The full implementation
also handles captures, amount validity and key conflicts independently of
the model. The production-style function `process` never invokes
`spec_reply` or `spec_step`.

This is a genuinely separate algorithm for computing ledger state. The
specification recomputes totals from the receipts; the processor
incrementally maintains them.

## 7. Connect the implementation to the verifier

Part 1 used a single transition function for the model checker and demo.
Here that would miss the point. We want the verifier to **exercise the actual
implementation and compare its observable behaviour against the model**.

The `Processor` wraps the ledger and most recent reply. Through Blood's
`verify.Sut` interface (system under test), the checker can reset the
processor, apply a request using the actual `process` function, and observe
its ledger.

```blood
impl verify.Sut<Ledger, Request> for Processor {
    fn reset(mut sut: Self) {
        sut.ledger = empty_ledger()
        sut.last_reply = .InvalidAmount
    }

    fn apply(mut sut: Self, r: Request) fails { verify.Refused } {
        sut.last_reply = process(mut sut.ledger, r, sut.mutation)
    }

    fn observe(sut: Self) -> Ledger { sut.ledger }
}
```

The `verify.Snapshot` interface saves and restores the full ledger so that
the checker can explore different branches from the same concrete state.
The previous reply is deliberately excluded from snapshot identity and
overwritten on every request; it does not influence any future decision.
The mutation mode is constant for a particular run.

We also define a projection, a map from concrete implementation state to
the abstract specification state.

```blood
pub fn project(ledger: Ledger) -> State {
    State {
        capture_a: ledger.capture_a, capture_b: ledger.capture_b,
        refund_a: ledger.refund_a, refund_b: ledger.refund_b,
        captured: ledger.captured, refunded: ledger.refunded,
        outstanding: ledger.balance,
    }
}
```

It is essential to preserve the **actual** cached balance. If the projection
recomputed it, we might hide precisely the bug we want to find.

## 8. Refinement: prove the implementation matches the specification

Conceptually, refinement asks whether the following diagram commutes for
every reachable concrete state and permitted request:

```mermaid
flowchart TD
    I0["Concrete ledger before"] -->|process request| I1["Concrete ledger after"]
    I0 -->|project| S0["Abstract state before"]
    I1 -->|project| S1["Abstract state after"]
    S0 -->|spec_step request| S1
```

The state after the top path, when projected, must equal the state after the
bottom path.

But there is another requirement: the reply from the top path must equal
the reference reply `spec_reply` too. Otherwise an incorrect implementation
could leave the ledger unchanged but falsely tell the customer their
transaction succeeded.

Blood exposes this through `Spec.try_refine_out`. Here is the actual
verification test in [`main.blood`](main.blood):

```blood
test "implementation refines the specification including its replies" {
    let spec = verify.spec<PaymentSpec, State, Request>(PaymentSpec {})
    let space = spec.explore(.{ name: "payment-specification" })
    let sut = processor(.None)
    let report = spec.try_refine_out(
        space, mut sut, .{ name: "processor" },
        |ledger: Ledger| -> State { project(ledger) },
        |s: State, r: Request, code: Processor| -> bool { code.last_reply == spec_reply(s, r) },
    )
    let assert .Proved { stats: .Graph { states, edges, .. } } = report
    assert states == 65
    assert edges == 1300
}
```

The two closures tell Blood how to interpret the concrete state's fields
and compare its observed reply to the expected reply for the *pre-state*
and request.

The underlying [verification package](https://github.com/anomalyco/blood/blob/v0.0.28/pkg/verify/conform.blood)
explores reachable concrete snapshots, compares projected states, checks
outputs, and checks that snapshots restore correctly. This is an exhaustive
finite refinement check, not a random walk or a symbolic verification
condition solver. The state exploration and refinement gates demand
`.Proved`, not merely an absence of reported failures.

Blood returned `.Proved` for all 65 states and 1,300 transitions of the
correct processor. Given the model assumptions, this transfers the safety
invariants of the specification to the modeled implementation.

## 9. Mutation 1: refund the customer twice

Change the behaviour of the duplicate-refund branch so that an already
accepted refund moves money again:

```blood
if existing != 0 {
    if existing != r.amount { return .KeyConflict }
    if mutation == Mutation.DoubleRefund {
        ledger.refunded += r.amount
        ledger.balance -= r.amount.to_i16()
    }
    return .Accepted { amount: existing }
}
```

With `Mutation.DoubleRefund`, Blood reports `.Violated`:
`ConformDrift`. Our third test asserts that the counterexample consists of
exactly these three requests.

| Request | Reference captured | Reference refunded | Mutant refunded | Mutant balance |
|---|---:|---:|---:|---:|
| Capture A, 1 | 1 | 0 | 0 | 1 |
| Refund A, 1 | 1 | 1 | 1 | 0 |
| Refund A, 1 (retry) | 1 | 1 | **2** | **−1** |

The implementation's result at that edge violates both the model's
expected totals and the accounting invariant. The test does not direct
the explorer along this particular sequence; it checks the witness Blood
actually returns.

This is the outbound-money analogue of Part 1's duplicate capture, but in
Part 2 the independent correct specification caught an error in a
separate implementation.

## 10. Mutation 2: correct balances, wrong response

A subtler error is to report success for a request exceeding the available
amount, while leaving the ledger unchanged:

```blood
if r.amount.to_i16() > ledger.balance {
    if mutation == Mutation.FalseSuccess { return .Accepted { amount: r.amount } }
    return .ExceedsAvailable
}
```

The corresponding capture branch contains the same mutation.

The fourth test runs the mutant twice:

- `try_refine` checks state only, and returns `.Proved`. The ledger is
  unchanged exactly as the specification requires.
- `try_refine_out` checks state and response, and returns `.Violated`
  with `ConformOutput` and a one-request witness.

This is a useful example of a **missing specification**: stating the correct
accounting invariant is not enough to specify the API's observable contract.
A stronger verification target catches an error the weaker one permits.

## 11. A finite proof is not a partial search

The fifth test intentionally stops the reference exploration at depth 1.
Blood reports `.Bounded`. Attempting to prove refinement against that
incomplete graph returns `.Unknown { reason: .IncompleteSpace, .. }`.

This is why CI checks explicit proof verdicts. A failure to find a
counterexample before hitting a resource limit is not proof. Similarly,
running the 20 requests only in the initial state isn't enough: most
interesting refund behaviour occurs after a successful capture.

## 12. Run it, then break it

Follow the [installation instructions](README.md#run-it) and run:

```sh
./check.sh
```

The checker and linter pass, and all five Blood VM tests pass on pinned
version 0.0.28. Changes trigger the same checks in GitHub Actions.

Now remove the condition `mutation == Mutation.DoubleRefund` in the
duplicate-refund branch (make that branch always move money again).
Run the checks again. The previously correct processor no longer refines
the specification, so the second test fails even though the independent
reference model still passes. Restore the condition afterwards.

Alternatively, make the false-success behaviour unconditional in the
over-limit branches. The state-only proof continues to pass, but the
response-aware proof fails.

## 13. Limits of this proof

The proof holds **for the finite model**: one authorization of three units,
two keys of each kind, and the twenty requests per reachable state described
above. It covers arbitrary request sequences within that domain, not all
possible real-valued authorizations or every `u8` value.

Keys are scoped to the payment and operation kind. Retrying with a different
key is interpreted as a new operation; Part 1 showed why the caller must
preserve the original key. We assume serial execution, immutable retained
successful-key records, and atomic state changes. An implementation storing
that state across a real database and remote payment gateway would need
additional crash/concurrency and persistence verification. No fees,
currency conversions, reversals, provider-specific error semantics,
authorization changes or settlement are modeled.

The purpose of this small executable example is to demonstrate the
specification/implementation separation and finite refinement proof. It is
not a guarantee about an unmodeled external processor.

## 14. What about general-purpose proof, like Rattle?

[Rattle + AnTT](../rattle-securities-matching/TUTORIAL.md) can express
preconditions, postconditions, and mathematical proofs in its verification
workflow. Rather than enumerate a finite set of inputs, a symbolic contract
verifier tries to prove a formula for every admissible input.

For instance, we might want a theorem about a capture/refund routine:
for arbitrary valid amounts, if the request respects its preconditions, the
result satisfies the accounting invariants and preserves the appropriate
key records. A verifier would need to address machine integer overflow,
branching, and any loops or calls rather than rely on our small state domain.

Blood already supports refinement types and `requires` / `ensures`
annotations, but its upstream
[security policy](https://github.com/anomalyco/blood/security) explicitly says
these function contracts are runtime checks, not proofs. The formal engine
used in this tutorial is `pkg/verify`'s explicit-state checker, not an SMT
solver for arbitrary source-level contracts.

There is ongoing experimental work on a general-purpose, opt-in SMT-based
contract-proving mode. See the upstream
[GitHub discussion #1478: Opt-in static/SMT proving mode for refined types and requires/ensures contracts](https://github.com/anomalyco/blood/issues/1478)
and the contributor's [experimental verification branch](https://github.com/eeeebbbbrrrr/blood/tree/verification).
Its reported approach uses verification conditions and an SMT solver to
reason statically over supported contracts, including modular reasoning and
loop invariants. Unsupported obligations or inconclusive solver results must
not be treated as proofs.

At the time of this tutorial, that work is experimental and not part of the
released Blood 0.0.28 toolchain used here. We have not run or relied on that
branch. If it becomes a supported upstream feature, a natural Part 3 would be
to prove the capture/refund accounting contracts for arbitrary admissible
amounts directly on the implementation, rather than constrain the proof to
a tiny explicit state space.
