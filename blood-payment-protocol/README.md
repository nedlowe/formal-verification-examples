# Payment retries without double debits — Blood

A payment processor captures a payment, but its acknowledgement is lost. The
client times out and retries. Can the customer be debited twice?

This example uses [Blood](https://blood-lang.org/) and its first-party
[`verify` package](https://github.com/anomalyco/blood/tree/v0.0.28/pkg/verify)
to exhaustively explore a small payment protocol, not just a list of example
transactions.

**Start with [the walkthrough](TUTORIAL.md).**

## Run it

Install Blood 0.0.28 (Linux/macOS; see the official site for platform support):

```sh
curl -fsSL https://blood-lang.org/install.sh -o /tmp/install-blood.sh
sh /tmp/install-blood.sh --version 0.0.28
export PATH="$HOME/.blood/bin:$PATH"
```

From this directory:

```sh
./check.sh
```

The script fetches the locked dependency, type-checks and lints the Blood
source, and executes all four tests using Blood's VM engine, including the
exhaustive verifier. It is also the CI gate. Tested locally on Blood 0.0.28:

```text
ok listed=0 picked=4 executed=4 passed=4 failed=0 skipped=0 refused=0
```

| Model | Verified outcome |
|---|---|
| Stable idempotency key | `.Proved`: 6 reachable states, 8 edges |
| Change the key on timeout | `.Violated`: shortest double-debit trace has 5 actions |
| Stable key, artificially truncated exploration | `.Bounded`: not a proof |

Optionally, `blood run --frozen` prints a readable verdict and replays the
counterexample. This uses native compilation (requires a supported Clang
toolchain); the required verification gate uses the VM and needs no Clang.
The native demo was type-checked but not executed in the development
environment.

## What exactly is proven?

Every reachable state of the stable-key model satisfies:

- The payment is captured at most once.
- An acknowledged payment has been captured exactly once.
- The count of captures agrees with the provider's idempotency records.

These properties hold for any number of retries admitted by this finite model,
including indefinitely many lost requests or acknowledgements. The verifier
deduplicates states when traversing retry cycles.

## What is not proven?

This is a model of one payment, one provider, two key identities and at most
one request or response in flight. It assumes the provider atomically
deduplicates and records the capture, retaining its idempotency record.
Concurrent requests, delayed or reordered messages, crashes, persistence,
key expiry, multiple payments, reversal and settlement are outside the model.
It does not prove eventual success during network failure, nor prove that an
external provider implements the modeled atomic operation correctly.

The mutant changes from A to B on the first timeout; further timeouts keep B.
It is enough to expose the bug, without modelling an unbounded supply of keys.

## Files

- [`main.blood`](main.blood): transition function, model adapter, four executable
  verification tests and a demonstration.
- [`TUTORIAL.md`](TUTORIAL.md): the business rules, state graph, checker and mutation.
- `package.blood` / `package.lock`: pinned Blood toolchain and verification package.
- [`check.sh`](check.sh): the exact required checks used by CI.
