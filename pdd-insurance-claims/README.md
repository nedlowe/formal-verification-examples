# Insurance claim payouts — TypeScript with PDD Kit

Use [GitHub Next's Proof-Driven Development Kit](https://github.com/githubnext/pdd-kit)
to verify a pure function **in the actual TypeScript module that ships**.
Unlike the finite Blood examples, this is a symbolic, unbounded-integer
contract proof (subject to the stated preconditions and the trusted
translation).

## Business problem

A single eligible insurance claim pays nothing below or at its excess.
Above the excess, an illustrative policy pays 80% of the remainder, rounded
down to a whole cent, up to the remaining annual insurer payout limit.

Start with the [walkthrough](TUTORIAL.md) and [policy decisions](POLICY.md).

## Run it

Requirements: Node.js 24.x and npm, Bash, Git, and network access for the
pinned proof tools. The example was developed with Node.js 24.24.0, PDD Kit
0.0.20, LemmaScript 0.6.19 and Lean 4.34.0 (PDD Kit pins the latter tools).

Install PDD Kit without modifying your coding agents' settings (Linux/macOS):

```sh
curl -fsSL https://raw.githubusercontent.com/githubnext/pdd-kit/0.0.20/scripts/install.sh -o /tmp/install-pdd-kit.sh
bash /tmp/install-pdd-kit.sh --version 0.0.20 --minimal
export PATH="$HOME/.local/bin:$PATH"
```

From this directory:

```sh
./check.sh
```

It installs the locked TypeScript dependencies, runs the type checker and
tests, installs the proof backend, checks that generated Lean matches the
TypeScript, builds the proofs and runs the generated PDD Kit trust gate.
The first run downloads Lean and its prebuilt libraries (large downloads).
The GitHub Actions workflow runs the same gate.

TypeScript can also run independently of the proof tools:

```sh
npm ci
npm run typecheck
npm test
node --input-type=module -e 'import {claimPayout} from "./src/payout.ts"; console.log(claimPayout(10000n, 1000n, 500000n))'
```

The result is `7200n` cents. The `n` suffix is TypeScript/JavaScript's
`bigint` notation, not a floating point number.

## What's covered

- A Lean theorem for the actual TypeScript `claimPayout` as translated by
  LemmaScript: no negative payment, no payment above the annual limit, zero
  at/below the excess, exactly the largest whole-cent payment respecting the
  rate and cap.
- Five positive proof-oriented tests (SPOTs) establishing exact answers from
  the published contract, and four false alternatives that the trust gate must
  not prove.
- Normal TypeScript tests: eight tests, including a brute-force oracle over
  3,375 small valid inputs and a sample beyond the safe range of JavaScript
  `number`.

The proof assumes eligible amount, excess and remaining limit are
nonnegative `bigint`s. It trusts the toolchain and TypeScript-to-Lean
translation; the contract is not a runtime input-validation hook, proof of
eligibility, or a distributed claims-system guarantee.

## Files

| File | Role |
|---|---|
| [`POLICY.md`](POLICY.md) | Human-facing decision review for the example |
| [`src/payout.ts`](src/payout.ts) | Ordinary TypeScript plus formal contracts in comments |
| `src/payout.types.lean`, `src/payout.def.lean` | Generated from the TypeScript by LemmaScript; do not edit |
| [`src/payout.proof.lean`](src/payout.proof.lean) | Lean proof of the generated contract |
| [`src/payout.test.ts`](src/payout.test.ts) | Proof-oriented SPOTs, deliberately false twins and runtime tests |
| `src/payout.test.types.lean`, `src/payout.test.def.lean`, `src/payout.test.proof.lean` | Generated SPOT contracts and their proofs |
| [`tests/runtime.test.ts`](tests/runtime.test.ts) | Conventional tests and finite brute-force oracle |
| [`check.sh`](check.sh) | Reproducible verification gate |
| [`../.github/pdd-kit/`](../.github/pdd-kit/) | PDD Kit-generated trust gate, audit program and pinned backend lock |

PDD Kit is a research prototype. The example uses its installed backend and
trust-gate CLI directly; it does not claim to reproduce every optional
agent orchestration, independent-review or spec-quality campaign step.
