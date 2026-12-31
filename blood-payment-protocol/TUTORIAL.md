# Walkthrough: prove a payment retry protocol safe with Blood

## 1. The business problem

Suppose your application calls a card payment provider to capture £100.
The provider processes the capture successfully. Unfortunately, the
response never arrives. Your service sees a timeout, not a success.

It cannot distinguish between:

- The request never reached the provider.
- The provider captured the payment, but its response was lost.

Not retrying could mean the merchant is never paid. Blindly retrying could
charge the customer £200. The usual solution is an **idempotency key**:
the same logical payment must reuse the same key across attempts.

The provider remembers successful keys. Receiving a previously captured key
returns success without performing another capture.

The bug we want to find is deceptively simple: the application generates a
new idempotency key when retrying.

## 2. Why Blood is a different example

The [Bend example](../bend-payment-allocation/TUTORIAL.md) proves arithmetic
properties of an allocation, and the [Rattle example](../rattle-securities-matching/TUTORIAL.md)
specifies properties of a matching algorithm. Here the danger is not an
individual calculation: it is a sequence of events across a protocol.

Blood's first-party `verify` package lets us define the possible states, the
events that can take place, and the safety invariants. Its exhaustive graph
explorer checks the invariants at **every reachable state**. If they fail, it
returns a shortest counterexample trace.

This is explicit-state model checking. The checker runs as part of our tests;
Blood is not automatically proving every function correct while compiling it.

## 3. Define the state

All the code in this walkthrough comes from [main.blood](main.blood), which
is a complete, runnable Blood program.

```blood
@derive(Copy, Eq, Ord, Hash)
pub enum Phase { Ready, RequestInFlight, ReplyInFlight, Complete }

@derive(Copy, Eq, Ord, Hash)
pub enum Action { Send, DropRequest, Capture, DropReply, DeliverReply }

@derive(Copy, Eq, Ord, Hash)
pub struct State {
    pub phase: Phase,
    pub key_b: bool,
    pub seen_a: bool,
    pub seen_b: bool,
    pub debits: u8,
}
```

A state is everything necessary to decide what can happen next:

| Field | Meaning |
|---|---|
| `phase` | Where the application is in its request/response cycle |
| `key_b` | False means key A; true represents a different key B |
| `seen_a`, `seen_b` | Which keys the provider has already captured |
| `debits` | Number of actual money-moving captures (not API requests) |

We model just the *identity* of the keys; their actual UUID values do not
matter. Two keys suffice to expose the retry bug. The derives make the state
copyable and comparable, so the explorer can identify a state it has already
visited.

```blood
pub fn initial() -> State {
    State { phase: .Ready, key_b: false, seen_a: false, seen_b: false, debits: 0 }
}
```

Initially, no request is in flight, no key has been captured, and no money
has moved.

## 4. Implement the protocol

The contract for the transition function is straightforward: given a state
and an event, return the next state (`.Some(next)`), or `.None` if that event
is not legal in the current phase.

```blood
pub fn transition(s: State, a: Action, rekey_on_timeout: bool) -> Option<State>
```

There are five possible events:

| Event | Current phase | Next phase | Effect |
|---|---|---|---|
| Send | Ready | RequestInFlight | Submit the capture request |
| DropRequest | RequestInFlight | Ready | Request lost; client times out |
| Capture | RequestInFlight | ReplyInFlight | Provider deduplicates and captures if needed |
| DropReply | ReplyInFlight | Ready | Acknowledgement lost; client times out |
| DeliverReply | ReplyInFlight | Complete | Application receives success |

Look at the provider's capture logic, inside the `match a` in `transition`:

```blood
.Capture => {
    if s.phase != Phase.RequestInFlight { return .None }
    if s.key_b {
        if !s.seen_b {
            next.debits += 1
            next.seen_b = true
        }
    } else {
        if !s.seen_a {
            next.debits += 1
            next.seen_a = true
        }
    }
    next.phase = .ReplyInFlight
},
```

A repeated key does **not** increment `debits`. It still returns a success
reply. The increment and key record occur in a single atomic model transition.
A real provider would need to achieve that atomicity using its own durable
transaction or equivalent mechanism.

The crucial choice is what happens on timeout:

```blood
.DropReply => {
    if s.phase != Phase.ReplyInFlight { return .None }
    next.phase = .Ready
    if rekey_on_timeout { next.key_b = true }
},
```

With `rekey_on_timeout: false`, the application preserves key A. With it
enabled, the client switches to key B. The same choice applies to a lost
request. The buggy mode deliberately switches once, rather than generating
infinitely many different keys.

## 5. Tell the checker what can happen

The `verify` library uses a `Model<State, Action>` interface. The model
adapter supplies four things:

- `init`: the initial states.
- `actions`: all legal actions from the current state.
- `step`: how an action changes the state.
- `check`: the safety conditions that must always hold.

Here is the adapter's action enumeration and transition:

```blood
fn actions(_m: Self, s: State, mut out: Vec<Action>) {
    match s.phase {
        .Ready => out.push(.Send),
        .RequestInFlight => {
            out.push(.DropRequest)
            out.push(.Capture)
        },
        .ReplyInFlight => {
            out.push(.DropReply)
            out.push(.DeliverReply)
        },
        .Complete => {},
    }
}

fn step(m: Self, s: State, a: Action) -> Option<State> {
    transition(s, a, m.rekey_on_timeout)
}
```

We don't write a second, toy implementation for the checker: it calls the very
same transition function as the direct replay test and demonstration.

The environment is nondeterministic. For instance, the checker explores
*both* a capture and a lost request from `RequestInFlight`. We do not tell
it that the network behaves nicely.

## 6. Write the business invariants

This is the important bit. Inside the model's `check` function:

```blood
if s.debits > 1 {
    broken.push(verify.FailureId.invariant("payment", .Custom("double-debit")))
}

if s.phase == Phase.Complete && s.debits != 1 {
    broken.push(verify.FailureId.invariant("payment", .Custom("false-success")))
}

let records: u8 = (if s.seen_a { 1u8 } else { 0u8 }) + (if s.seen_b { 1u8 } else { 0u8 })
if records != s.debits {
    broken.push(verify.FailureId.invariant("payment", .Custom("record-drift")))
}
```

The three invariants are separate from the protocol implementation:

1. **At most one debit** for one logical payment.
2. **No false success:** an acknowledged payment has actually been captured.
3. **Record consistency:** the recorded captured keys agree with the number of captures.

Checking only the final state would miss a double debit before the final
acknowledgement. Blood checks intermediate states too.

## 7. Prove the stable-key implementation safe

The first executable test is:

```blood
test "stable key: every reachable state is safe" {
    let spec = verify.spec<Payment, State, Action>(Payment { rekey_on_timeout: false })
    let report = spec.try_explore(.{ name: "stable-key" })
    let assert .Proved { stats: .Graph { states, edges, .. } } = report.verdict
    assert states == 6
    assert edges == 8
}
```

The proof gate specifically demands `.Proved`, rather than merely demanding
that no counterexample has been found yet. It also confirms the expected graph
size. If exploration is truncated, refused or violated, the assertion fails.

Here is the entire reachable state graph for the stable-key case. The number
in each node is the count of actual debits; the key is A in all nodes.

```mermaid
flowchart TD
    R0["Ready · 0"] -->|Send| Q0["RequestInFlight · 0"]
    Q0 -->|DropRequest| R0
    Q0 -->|Capture| P1["ReplyInFlight · 1"]
    P1 -->|DropReply| R1["Ready · 1"]
    P1 -->|DeliverReply| C1["Complete · 1"]
    R1 -->|Send| Q1["RequestInFlight · 1"]
    Q1 -->|DropRequest| R1
    Q1 -->|Capture: duplicate| P1
```

Blood 0.0.28 exhaustively explored these **6 states and 8 edges** and returned
`.Proved` in the test.

Six is not a limit on the number of retries: cycles return to an already
visited state. In a finite graph, checking each reachable state once is
sufficient to establish the invariant even for paths of arbitrarily many
steps. This is why the result is more than six test cases.

## 8. Introduce the bug and ask Blood to find it

The second test builds the same model with `rekey_on_timeout: true`. It
specifically expects `.Violated` and the failure ID `double-debit`, plus
the exact five actions in the shortest witness. The checker found this trace
without being given the sequence in its model:

| Step | Event | Key after event | Debits after event |
|---:|---|---|---:|
| 0 | Initial state | A | 0 |
| 1 | Send | A | 0 |
| 2 | Capture | A | 1 |
| 3 | DropReply | B | 1 |
| 4 | Send | B | 1 |
| 5 | Capture | B | **2** |

The fourth step is a retry of the same logical payment; the fifth step looks
like a legitimate new request to the payment provider because its key is
different. The customer has been charged twice *before* any acknowledgement.

This test passes precisely because Blood identifies the intended defect.
If it ever fails to find it, our verification tests fail.

## 9. A successful retry and a deliberately incomplete proof

A third test directly replays the successful stable-key recovery:

```text
Send → Capture → DropReply → Send → Capture → DeliverReply
```

It asserts that the payment reaches `Complete`, only one debit occurred,
and only key A was captured. This is a conventional test of one scenario.

A fourth test deliberately restricts exploration to `max_depth: .Some(1)`.
It asserts that Blood says `.Bounded { reason: .MaxDepth, .. }` rather than
`.Proved`. Absence of a discovered bug in an incomplete exploration is not
a proof.

## 10. Run the checks and break the proof yourself

Follow the [installation instructions](README.md#run-it), then:

```sh
./check.sh
```

The script uses Blood's VM test engine and checks the type checker and linter
too. All four tests pass on Blood 0.0.28. GitHub Actions runs the same script
when this example changes.

Now, in `transition`, try changing the `DropReply` arm:

```blood
if rekey_on_timeout { next.key_b = true }
```

to:

```blood
next.key_b = true
```

The previously safe implementation now rekeys after a lost reply. Run
`./check.sh` again. The first test can no longer assert `.Proved`, and
the direct retry test can no longer assert that just one debit occurred.
Restore the original code afterwards.

## 11. What the proof buys us — and what it doesn't

In ordinary code you can place an assertion on the debit count, but it only
fires on execution paths you actually exercise. Tests need someone to
identify and run representative event sequences. This checker enumerates
all reachable states of the model and checks every invariant, including those
arising from unlucky event sequences.

This is a **safety** proof: something bad never happens. It is not a
**liveness** proof that the payment eventually completes. If the network keeps
dropping requests forever, the protocol can keep retrying forever and remain
safe. The successful replay is evidence that completion is possible, not a
guarantee of eventual completion.

Also, the real distributed system is more complex. This model assumes one
payment, serialized requests, retained idempotency records, and atomic
provider capture. It doesn't prove the actual provider, database, key
creation or network behave this way. A production verification effort would
extend the model and establish that the implementation conforms to it.

The key distinction is between proving every path through the **specified
model** and proving the entire deployed system. Blood gives us the former.

## 12. How does this compare with Temporal?

[Temporal](https://temporal.io/) and Blood are complementary: Temporal
provides durable workflow execution, while Blood checks the correctness of
a protocol model.

In Temporal, the payment capture would be an Activity. If a worker
successfully charges the customer but crashes before reporting completion to
Temporal, the Activity may be retried. Temporal's event history preserves
the workflow's recorded progress, but it cannot undo an external side effect
or guarantee that an external service processes a charge exactly once.

The Activity must therefore reuse a stable idempotency key, and the payment
provider must enforce it. This is precisely the failure mode explored in
this tutorial. See Temporal's [Activity Definition: Idempotency](https://docs.temporal.io/activity-definition#idempotency).

| | Temporal | Blood |
|---|---|---|
| Purpose | Durable workflow execution | Formal verification of a protocol model |
| When | Production runtime | Development / CI |
| Failed request | Retries according to its retry policy | Explores the possible consequences of a retry |
| Incorrect business logic | Can execute it reliably, even if it is wrong | Can produce a counterexample to a specified invariant |
| State exploration | Replays recorded execution history to recover workflow state | Exhaustively explores reachable states of the finite model |

You could verify the payment protocol in Blood and implement its orchestration
in Temporal. The remaining engineering task is ensuring that the real
implementation conforms to the verified model, including the assumptions
about durable, atomic provider-side deduplication.

**Temporal helps execute the workflow reliably; Blood helps establish whether
the workflow's modeled behaviour is correct.**

## 13. Continue to Part 2

[Payment capture and refund correctness](../blood-payment-refinement/TUTORIAL.md)
extends these idempotency rules with partial captures and refunds. It separates
the mathematical reference specification from the incremental processor and
uses Blood refinement to prove that the implementation matches both state
transitions and responses.
