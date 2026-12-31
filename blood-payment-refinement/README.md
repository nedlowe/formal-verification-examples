# Payment capture and refund correctness — Blood, Part 2

In [Part 1](../blood-payment-protocol/TUTORIAL.md), we verified that retrying
a payment after a lost acknowledgement cannot cause a double debit, provided
its idempotency key stays the same. Here we go a step further: specify the
business rules independently, then use Blood's `verify` package to check
a **separate implementation** against that specification.

Start with the [walkthrough](TUTORIAL.md).

## Run it

Install Blood 0.0.28 using the [Part 1 instructions](../blood-payment-protocol/README.md#run-it).
Then, from this directory:

```sh
./check.sh
```

This bootstraps the pinned `verify` dependency, refuses any lock change,
runs the type checker and linter, and executes five tests with the Blood VM.
GitHub Actions runs the same script. The tests were executed on Blood 0.0.28:

```text
ok listed=0 picked=5 executed=5 passed=5 failed=0 skipped=0 refused=0
```

| Check | Verified outcome |
|---|---|
| Mathematical specification invariants | `.Proved`: 65 reachable states, 1,300 edges |
| Independent processor, state and responses | `.Proved`: 65 reachable states, 1,300 edges |
| Double-refund mutant | `.Violated`, 3-action state-drift witness |
| False-success mutant | State-only `.Proved`, output-aware `.Violated` |
| Incomplete graph | `.Bounded` exploration, `.Unknown` refinement |

An optional `blood run --frozen` native demonstration displays verdicts
and witnesses. It was type-checked but not executed locally; the mandatory
verification tests run on the VM without requiring Clang.

## What's proven?

The model's captured total never exceeds the authorization, the refunded
total never exceeds the captured total, and the outstanding balance equals
captures less refunds. Accepted-key records are consistent with the totals.
The independent implementation conforms to the model in every reachable
state and for every offered request, including rejected requests and
successful replays with the same key and amount.

## What isn't proven?

This example uses one payment, a three-unit authorization, two capture keys
and two refund keys, and request amounts 0 through 4. Finite exhaustive
refinement is not a symbolic proof covering arbitrary amounts or keys. Each
key is scoped to the operation kind and logical payment, successful
operations' records persist, and requests are serialized. Only successful
operations reserve a key. Real databases, network concurrency, TTLs, crash
atomicity, and changed idempotency keys are outside this proof.

## Files

- [`spec.blood`](spec.blood): independent mathematical specification.
- [`processor.blood`](processor.blood): separate incremental implementation,
  projection, snapshot and two deliberate mutation modes.
- [`main.blood`](main.blood): five executable verification tests and optional demo.
- [`TUTORIAL.md`](TUTORIAL.md): step-by-step walkthrough and general-purpose proof discussion.
- `package.blood` / `package.lock`: pinned compiler and `verify` dependency.
- [`check.sh`](check.sh): the CI proof gate.
