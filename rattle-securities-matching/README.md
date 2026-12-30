# Securities matching: Rattle + AnTT

A walkthrough of **functional correctness**, not merely arithmetic safety.
Match an incoming buy limit order against two resting sell orders, honouring
price-time priority, the limit price, exact share conservation and maximal
execution. See [TUTORIAL.md](TUTORIAL.md) for the rules, contracts, mathematical
model and proof walkthrough.

This is deliberately a two-slot order book. The slots may arrive in either
order, and prices, sequences, quantities and limit are arbitrary unsigned
64-bit integers. Two slots are enough to expose both price priority and FIFO
priority; it is not a production exchange or a proof for arbitrary book sizes.

## Files

| File | Responsibility |
| --- | --- |
| [src/lib.rt](src/lib.rt) | Rattle matcher, contracts and book quantity update |
| [specs/Lib.antt](specs/Lib.antt) | Independent business predicates, mathematical model, universal AnTT theorems |
| [proofs/Lib.antt](proofs/Lib.antt) | Tactic rule set for Rattle-generated proof obligations |
| [tests/behaviour.rs](tests/behaviour.rs) | Examples, word boundaries, 6,561 small-domain cases against a sorting oracle |
| [tests/model_crosscheck.py](tests/model_crosscheck.py) | Optional independent SMT sanity check (manually translated model, not an AnTT verdict) |
| [check-model.sh](check-model.sh) | Standalone check of the exact AnTT source, with no cached verdict |
| [check-behaviour.sh](check-behaviour.sh) | Compile the Rust-compatible implementation and test it |
| [check-rattle.sh](check-rattle.sh) | Full Rattle proof gate, requiring a bootstrapped compiler |

## Run it

The upstream release is pinned in [RATTLE_COMMIT](RATTLE_COMMIT): Rattle and AnTT
come from the **same** checkout. AnTT requires the Rust nightly specified by
upstream (`nightly-2026-08-15`). Install Python 3, GCC, Git, Rustup and Bash.

From this folder:

```sh
git clone https://github.com/anthropics/rattle.git ../rattle-upstream
git -C ../rattle-upstream checkout --detach "$(cat RATTLE_COMMIT)"
export RATTLE_REPO="$(realpath ../rattle-upstream)"

# Build the standalone proof checker.
(cd "$RATTLE_REPO/antt" && cargo build --release --locked -p antt)

# Check the mathematical rules/model theorems.
./check-model.sh

# Run behavioural tests on the implementation's Rust-compatible subset.
./check-behaviour.sh
```

### Full verification of the Rattle implementation

This is a separate, stronger check. Follow the upstream
[build instructions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source).
At this pinned revision, bootstrapping needs x86-64 Linux with AVX2,
roughly 32 GiB RAM, and takes around four to six hours on 12 cores; install
Bazelisk as `bazel` (the repository pins Bazel 9.3.1).

```sh
(cd "$RATTLE_REPO/antt" && rustup target add x86_64-unknown-linux-musl)
(cd "$RATTLE_REPO/rattle" && ./bootstrap.sh)
./check-rattle.sh
```

`./check.sh` runs all three checks and fails unless all three succeed. For
iteration after the full bootstrap, run `bazel run :securities_match.dev`
from this example, inspect outstanding goals and fill in any additional
proof terms needed in `proofs/Lib.antt`. A successful `.dev` process alone is
not a verification verdict; use the blocking build.

## Verification status

- Mathematical model: the standalone AnTT verdict was not yet obtained in
  this environment (the checker was still compiling). An independent SMT
  cross-check of the same mathematical formulas found all five negated laws
  unsatisfiable; that is not a verdict on the AnTT source or the binary.
- Implementation behaviour: the Rust-compatible source passes the five tests,
  including the 6,561-case exhaustive small domain.
- Rattle source-to-MIR proof: **not yet confirmed**. The complete bootstrap was
  not feasible in the development environment. The contracts and tactic rules
  are supplied, but may need additional proof terms when run against the
  compiler's generated obligations. Do not describe this example as an
  end-to-end verified matching engine.

CI is configured to run the standalone model checker and behavioural tests.
The workflow itself has not yet run. It does not
bootstrap Rattle or certify the Rattle executable.

## Optional independent model cross-check

The SMT check is not part of CI or the Rattle proof gate. To reproduce it in
a Python virtual environment:

```sh
python3 -m pip install z3-solver==4.15.4.0
python3 tests/model_crosscheck.py
```

It asks for a natural-number input that violates each manually translated law.
All five should be `unsat`. This increases confidence in the mathematical
statement but cannot establish that the AnTT checker accepts the proof terms.

## Boundaries

The two asks are from one instrument, with available quantities already known.
A sequence number is supplied by a trusted upstream sequencing system; in an
exact price/sequence tie, slot A wins. The matcher produces fill quantities
against stable slots. A fill executes at the corresponding resting ask price;
the matcher does not calculate fees, cash settlement or trade identifiers.
No concurrency, order cancellation, crossing sell orders, market orders,
icebergs, rejects, persistence, tick validation or venue-specific regulatory
rules are modeled. Zero quantities and zero demand are valid for this toy kernel.
Rattle/AnTT are experimental [research software with known verification gaps](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).
