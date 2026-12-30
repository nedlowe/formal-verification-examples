# Proving a securities matching algorithm

## 1. The business problem

Consider a continuous limit-order market with an incoming **buy** order.
The buyer specifies a quantity and a maximum price. The exchange has two
resting sell orders, A and B. Match the buy against the cheapest eligible
ask first. Among two asks at the same price, execute the older order first.
Continue until demand is satisfied or no eligible shares remain.

| Slot | Resting price (ticks) | Arrival sequence | Available shares |
| --- | ---: | ---: | ---: |
| A | 100 | 2 | 50 |
| B | 101 | 1 | 100 |

Buy 80 shares with limit 101: execute 50 against A at 100 and 30 against B
at 101. The remaining book is A: 0, B: 70. Although B arrived first, price is
the first priority. If both prices were 100, B's earlier sequence would win.
If the limit were 100, the result would instead be 50 against A, 0 against B,
and 30 unfilled.

The program returns the tuple `(fill_a, fill_b, unfilled_buy)` in stable slot
order, even when it executes B first. Applying a fill is a separate small
operation; the tuple is an allocation/delta, not a time-ordered trade log.

The two-slot scope is intentional: it isolates the mathematics of priority
without adding sorting, data structures or concurrency to the proof. All
quantities, prices and sequences can be any `u64` value.

## 2. Start with the specification, not the code

The business policy must survive any implementation change. Define five
independent properties:

| Contract | Meaning |
| --- | --- |
| Conservation | Each ask's fill is at most its available shares, and fills plus unfilled demand equal demand exactly. |
| Limit price | A positive fill implies its resting price is at most the buy limit. |
| Price priority | If a more expensive ask gets any shares, the cheaper ask must be exhausted. |
| Time priority | At equal prices, a newer ask can fill only after the earlier ask is exhausted. For identical sequence numbers, A wins. |
| Maximal execution | If the buyer still wants shares, every eligible ask must be exhausted. |

The last rule prevents an implementation that always returns zero fills;
conservation, limit and priority alone would accept that implementation.

## 3. Write these rules in AnTT

Open [specs/Lib.antt](specs/Lib.antt). AnTT is the mathematical language
used for Rattle contracts and proofs. Here is the price-priority predicate:

```haskell
abbrev pub price_priority : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0
price_priority pa pb qa qb fa fb =
    (pa < pb → 0 < fb → fa ≡ qa) ×
    (pb < pa → 0 < fa → fb ≡ qb)
```

Read it as:

- `pa`, `pb`: ask prices; `qa`, `qb`: available quantities;
  `fa`, `fb`: executed quantities. All six are mathematical natural
  numbers, `ℕ`.
- `Type 0`: a proposition represented as a type. An inhabitant is a proof.
- `→`: implication in a proposition (and function type in a signature).
- `×`: both component propositions must be proven.
- `≡`: mathematical equality.
- `abbrev pub`: public definition which the checker can unfold in proof
  search.

The first half says: *if A is cheaper than B, and B receives a positive fill,
then A's fill equals A's entire available quantity*. The second half is
the symmetrical rule. Neither assumes which ask happens to be stored first.

For example, with prices 100 and 101, quantities 50 and 100, fills 40 and 40
violate price priority: B got a fill while A still had 10 shares available.
They do not violate share conservation, illustrating why business-level
properties need to be stated explicitly.

FIFO is separate:

```haskell
abbrev pub time_priority : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0
time_priority pa pb sa sb qa qb fa fb =
    (pa ≡ pb → sa ≤ sb → 0 < fb → fa ≡ qa) ×
    (pa ≡ pb → sb < sa → 0 < fa → fb ≡ qb)
```

The condition on price equality means time does not override price. Slot A
breaks the exact tie. A real exchange would normally require unique arrival
identities.

Finally, the completeness requirement:

```haskell
abbrev pub maximal_execution : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0
maximal_execution pa pb limit qa qb fa fb r =
    (0 < r → pa ≤ limit → fa ≡ qa) ×
    (0 < r → pb ≤ limit → fb ≡ qb)
```

In words: if demand remains, there must be no eligible shares left on the
book. This is a negative and a positive assurance: you cannot overpay or
overfill, and you cannot silently under-execute an eligible order.

## 4. Build a mathematical model and prove it

The model allocates the smaller of available quantity and remaining demand
if the price crosses the limit; otherwise it allocates zero.

```haskell
abbrev pub fill : ℕ → ℕ → ℕ → ℕ → ℕ
fill price limit qty demand =
    cond (leb price limit) (cond (leb demand qty) demand qty) 0
```

`leb` is Boolean less-than-or-equal. `cond` is a mathematical conditional.
This is a value-level function in the proof language, unlike
`price_priority`, which defines a proposition.

`first_is_a` chooses the better price, and then the earlier sequence.
`fill_a`, `fill_b` and `remaining` define the result in stable slot order.

For instance, the theorem `model-price` says that for **every** choice of
the eight natural-number inputs, the model's results satisfy the independent
price priority predicate:

```haskell
pub model-price : (pa sa qa pb sb qb limit demand : ℕ) →
    price_priority pa pb qa qb
        (fill_a pa sa qa pb sb qb limit demand)
        (fill_b pa sa qa pb sb qb limit demand)
model-price pa sa qa pb sb qb limit demand =
    (λ cheaper traded. grind_qf, λ cheaper traded. grind_qf)
```

`grind_qf` is AnTT's tactic for proving quantifier-free goals with
equalities, Boolean case splits and arithmetic. The explicit parameters
make the universal claim; the tactic tries to construct a proof for
arbitrary parameters rather than enumerate inputs. The AnTT kernel
checks the term produced by the tactic. The pair contains two proof functions,
one per half of the symmetric predicate. Each function receives proofs of
the assumptions (the cheaper price and a positive competing fill) and must
produce a proof of exhaustion. There are separate theorems for the other
four laws.

The arithmetic here is over natural numbers, not `u64`. In particular,
subtraction on `ℕ` saturates at zero; this is **not** permission for the
machine implementation to underflow.

Run `./check-model.sh` to inspect the actual verdict.

## 5. Implement the machine-level function in Rattle

Open [src/lib.rt](src/lib.rt). The contract, not the implementation,
is the policy boundary. The function has eight scalar inputs because this
tutorial keeps generated data representations simple.

```rust
#[total]
pub fn match_order(
    pa: u64, sa: u64, qa: u64,
    pb: u64, sb: u64, qb: u64,
    limit: u64, demand: u64,
) -> (u64, u64, u64)
    ensures model_a { result.0 ≡ specs.fill_a pa sa qa pb sb qb limit demand }
    ensures model_b { result.1 ≡ specs.fill_b pa sa qa pb sb qb limit demand }
    ensures model_remaining { result.2 ≡ specs.remaining pa sa qa pb sb qb limit demand }
    ensures conservation { specs.conservation qa qb demand result.0 result.1 result.2 }
    ensures respects_limit_price { specs.respects_limit_price pa pb limit result.0 result.1 }
    ensures price_priority { specs.price_priority pa pb qa qb result.0 result.1 }
    ensures time_priority { specs.time_priority pa pb sa sb qa qb result.0 result.1 }
    ensures maximal_execution { specs.maximal_execution pa pb limit qa qb result.0 result.1 result.2 }
{
    if first_is_a(pa, sa, pb, sb) {
        let fa = fill(pa, limit, qa, demand);
        let fb = fill(pb, limit, qb, demand - fa);
        return (fa, fb, demand - fa - fb);
    }

    let fb = fill(pb, limit, qb, demand);
    let fa = fill(pa, limit, qa, demand - fb);
    (fa, fb, demand - fa - fb)
}
```

The same file defines `first_is_a` and `fill`; the latter promises
its result never exceeds either demand or supply.

- `#[total]` requires termination and no panic, within Rattle's documented
  resource/environment assumptions.
- `ensures name { ... }` names the postcondition. The propositions in braces
  are AnTT, not Rust, and are not evaluated on the trading path.
- `result.0`, `result.1`, `result.2` are the logical tuple fields.
- `specs.price_priority ...` refers to the predicate defined earlier.
  Rattle uses its model of machine integers as naturals.
- The first three postconditions link the implementation to the mathematical
  model. The remaining five express the business requirements directly.

In ordinary Rust you would use tests, assertions or a manually introduced
static analyzer to reason about these rules. In Rattle they become
verification conditions to be discharged before a verified build succeeds.

The proof for applying a fill illustrates a `requires` clause:

```rust
#[total]
pub fn apply_fill(qty: u64, executed: u64) -> u64
    requires { executed ≤ qty }
    ensures { result + executed ≡ qty }
{
    qty - executed
}
```

A verified caller must prove the precondition at the call. The matcher's
conservation contract supplies exactly that fact for each slot.
No extra runtime assertion of that precondition is inserted.

## 6. Connect the two layers

[proofs/Lib.antt](proofs/Lib.antt) registers the standard core tactic and the
mathematical model theorems as proof-search rules. Rattle generates the
specific proof obligations for the code. The intended proof structure is:

1. The comparator returns the decision specified by `first_is_a`.
2. Each machine `fill` returns the result specified by the mathematical
   `fill`, and cannot exceed supply or demand.
3. Those contracts show that each subtraction is safe, and the two output
   quantities equal the corresponding mathematical model results.
4. Rewrite the output values using the model equality contracts and apply
   the independently checked model-price, model-time, model-limit,
   model-conservation and model-maximal theorems.

This is modular: the matching function can reason about `fill` by its
contract rather than traversing its implementation. The formal Rattle
gate is the only way to determine whether the supplied tactics discharge
the generated obligations. A compiler can prove all the model laws yet
reject the machine implementation if its results differ from the model.

With the pinned toolchain bootstrapped, run `./check-rattle.sh`. For an
outstanding proof, `bazel run :securities_match.dev` prints the goal and the
facts available; use the exact generated identifiers to supply a handwritten
proof if needed. See the upstream [Rattle guide](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#proofs)
and [AnTT primer](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/primer.md).

## 7. Break the implementation

Try changing only the Rattle comparator from `sa <= sb` to `sa > sb`.
The function still compiles as ordinary Rust; on equal-price orders it can
jump the FIFO queue. `./check-behaviour.sh` rejects it. When the full proof
gate is operational, the fixed `first_is_a` contract should reject it for
arbitrary inputs, without testing every order book.

Then, separately, try changing the mathematical model's first-is-A tie
decision from `leb sa sb` to `leb sb sa` while keeping the independent
`time_priority` predicate intact. The model's proof obligation becomes
false: with equal prices, earlier A and positive B fill, the rule says
A must already be exhausted. Run `./check-model.sh` to see the verdict.
Restore the original code afterward.

A malicious implementation returning `(0, 0, demand)` would conserve
shares, honour the limit and never jump the queue, but fail maximal
execution. Proofs enforce what you specify, not what you intended to specify.

## 8. What this demonstrates for agentic development

A compliance/market-structure reviewer can inspect the independent predicates.
An AI agent can replace the implementation while preserving those predicates.
If the proof checker accepts the changed implementation, the claimed
properties hold relative to the reviewed model and verification assumptions.

This does **not** establish that a market's real regulatory rules are
completely captured, that sequence numbers are authentic, or that a
concurrent exchange is linearizable. Scaling to a real book introduces
a collection invariant, an inductive proof for arbitrary book length,
atomicity/concurrency proofs, settlement and resource constraints.
