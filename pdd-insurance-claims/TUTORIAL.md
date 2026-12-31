# Walkthrough: proof-driven development for an insurance claim in TypeScript

## 1. How PDD Kit differs from the previous examples

We have previously written proofs in Bend, Rattle/AnTT and Blood. Here we
start with an ordinary TypeScript application and keep the business logic in
TypeScript.

[GitHub Next's PDD Kit](https://github.com/githubnext/pdd-kit) provides a workflow
for a coding agent to clarify rules with the engineer, turn those rules into
formal specifications, write proofs, challenge the specifications and
wire verification into CI. It is not the theorem prover itself.

For TypeScript, the proof backend is
[LemmaScript](https://github.com/midspiral/LemmaScript), which translates a
supported subset of TypeScript and special comment annotations into Lean
with a program-verification library called Velvet. Lean checks the proofs.

```mermaid
flowchart TD
    P["Engineer reviews policy decisions"] --> S["TypeScript implementation + formal contracts"]
    S --> J["Node.js: actual app and tests"]
    S --> L["LemmaScript: generated Lean definitions and obligations"]
    L --> Q["Lean: proof of contract"]
    Q --> G["PDD Kit: trust audit and proof-oriented tests"]
    J --> G
    G --> C["CI gate: accept only if checks pass"]
```

There is no hand-written second implementation of the claim calculation
that could silently diverge from what the application executes.

## 2. Specify the insurance policy before writing the function

Say an insurer receives a claim of £100, to which a £10 excess applies.
The insurer covers 80% of the remaining £90. The nominal reimbursement
is £72. If only £50 of annual cover is left, the payout is £50.

| Step | Amount |
|---|---:|
| Eligible claim | £100 |
| Less excess | −£10 |
| Amount subject to co-insurance | £90 |
| 80% insurer share | £72 |
| Remaining annual limit | £50 |
| **Payout** | **£50** |

A policy owner (not a programmer guessing) should decide how rounding,
deductibles and limits interact. For this toy policy we choose:

- Apply the excess to the eligible amount; a claim at or below the excess
  pays zero.
- Apply the insurer's 80% co-insurance share after the excess.
- Round **down** to the whole cent, paying the maximum whole-cent amount
  permitted by that rate and the remaining annual limit.
- Apply the cap to the reimbursement, not to the original claim.
- A remaining limit of zero means no reimbursement.

See [POLICY.md](POLICY.md) for the decision record and numerical examples.
These are illustrative rules, not a real policy reviewed or approved by an
insurer.

### With PDD Kit as an agent integration

Install the pinned release as in the [README](README.md); the minimal install
does not configure coding agents. To add the skills to an agent on your
own system, follow [PDD Kit's installation guide](https://github.com/githubnext/pdd-kit/blob/0.0.20/docs/getting-started/installation.md)
(e.g. choose Codex using the installer's `--agents codex` instead of
`--minimal`).

Open the project in the configured coding agent and ask:

> Verify the calculation of one eligible insurance claim. Confirm the excess,
> 80% insurer reimbursement, whole-cent rounding and remaining annual payout
> cap against POLICY.md. Use the TypeScript implementation in src/payout.ts,
> not a rewritten calculation in another language.

Review each proposed rule, domain and edge case before saying:

> Prove the agreed rules, show me the trust assumptions, and add the proof to CI.

For larger projects, PDD Kit maintains a reviewable plan under `plans/` and
tracks the workflow. A single pure calculation can use its quick path; this
example has a decision record, the actual annotated code and direct CLI
verification. It does not claim that PDD Kit's separate automated reviewers
or full spec-quality campaign have been run.

## 3. Start with a normal TypeScript function

Here is the implementation in [src/payout.ts](src/payout.ts), with its
proof annotations omitted for now:

```typescript
export function claimPayout(
  eligibleCents: bigint,
  excessCents: bigint,
  remainingLimitCents: bigint,
): bigint {
  if (eligibleCents <= excessCents) {
    return 0n;
  }
  const coveredCents = ((eligibleCents - excessCents) * 4n) / 5n;
  return coveredCents > remainingLimitCents ? remainingLimitCents : coveredCents;
}
```

This is ordinary TypeScript. It uses arbitrary-precision integers rather than
JavaScript's binary floating-point `number`. Dividing a nonnegative
`bigint` by the positive literal `5n` truncates to a whole integer;
multiplying by 4 and dividing by 5 gives 80%.

The function has three inputs, does not use state, has no external calls, and
returns one value. That makes it a good first target for symbolic
verification, while a networked claims process would be substantially more
complex.

## 4. Add formal contracts to the *same* function

LemmaScript reads `//@` comments. Node.js ignores them. These are the actual
contracts in the source file:

```typescript
//@ requires eligibleCents >= 0n
//@ requires excessCents >= 0n
//@ requires remainingLimitCents >= 0n
// A payout is never negative or above the remaining annual limit.
//@ ensures \result >= 0n && \result <= remainingLimitCents
// A claim at or below its excess pays nothing.
//@ ensures eligibleCents <= excessCents ==> \result === 0n
// Above the excess, the payout never exceeds eighty percent of the eligible remainder.
//@ ensures eligibleCents > excessCents ==> 5n * \result <= 4n * (eligibleCents - excessCents)
// Unless the limit is exhausted, no additional whole cent can be paid at the stated rate.
//@ ensures eligibleCents > excessCents && \result < remainingLimitCents ==> 4n * (eligibleCents - excessCents) < 5n * (\result + 1n)
```

The three `requires` clauses are preconditions: the proof may assume them,
rather than establishing correctness when callers break them. In a real
claims service, the input boundary must check them and ensure that values
were parsed as exact integer cents. No runtime validation is provided by
these comments.

The four `ensures` lines say what must hold for the result for **every**
input satisfying the preconditions. `\result` names the returned value;
`P ==> Q` means that whenever P is true, Q must be true.

### Why specify the maximum permitted payout?

Let N be the positive eligible remainder, L the remaining annual limit,
and P the payout.

```text
0 ≤ P ≤ L
5P ≤ 4N
P < L  implies  4N < 5(P + 1)
```

The first two conditions alone would permit an insurer to pay zero or one
cent even for a large covered claim. The third rules out underpayment: if
there is limit left, the next whole cent would exceed the 80% reimbursement.

Taken together, these rules uniquely specify
`min(L, floor(4N / 5))` for positive N. For nonpositive N the separate
zero-payout clause applies. We have specified the answer with independent
mathematical inequalities, not copied the implementation's if-statements.

This distinction matters: a proof of an inadequate specification can allow a
business defect.

## 5. Generate Lean instead of translating the function by hand

After installing PDD Kit 0.0.20 and the pinned proof backend:

```sh
pdd-kit tool lemmascript install
eval "$(pdd-kit tool env)"
lsc extract src/payout.ts
lsc gen --backend=lean src/payout.ts
```

The extraction lists three preconditions and four postcondition lines (the
first is a conjunction, so the generated method has five ensures
obligations). Inspect what was parsed before relying on the proof.

Two files are generated in place:

- [payout.types.lean](src/payout.types.lean) contains the translated pure
  TypeScript function.
- [payout.def.lean](src/payout.def.lean) defines the method and the formal
  pre/postconditions.

For the code above, the generated function in `payout.types.lean` is:

```lean
def claimPayout (eligibleCents : Int) (excessCents : Int)
    (remainingLimitCents : Int) : Int :=
  if eligibleCents ≤ excessCents then
    0
  else
    let coveredCents := Int.tdiv ((eligibleCents - excessCents) * 4) 5
    if coveredCents > remainingLimitCents then
      remainingLimitCents
    else
      coveredCents
```

The generated method in `payout.def.lean` invokes this function and adds
the pre/postconditions. `Int.tdiv` models truncating division. As we only
divide a positive eligible remainder by a nonzero positive literal, the
values and rounding agree with the intended JavaScript bigint calculation.

Review the generated files, but **never edit them**: re-run `lsc gen` when
the TypeScript changes. CI checks their equality with freshly generated
files.

## 6. Write and check the Lean proof

The [payout.proof.lean](src/payout.proof.lean) file contains a real proof of
the generated method:

```lean
import «payout.def»

set_option velvet.semantics.termination "total"

prove_correct claimPayout by
  velvet_vcgen [claimPayout] with expose_names
  all_goals
    unfold Pure.claimPayout
    split
    · omega
    · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
      dsimp only
      split <;> omega
```

Velvet's verification-condition generator produces the obligations from the
generated contract. The tactics unfold the implementation, split each
branch, and discharge the linear integer arithmetic using Lean's `omega`
tactic. For the above-excess branch, the dividend is nonnegative, so
truncating division agrees with Euclidean division.

No list of sample input amounts appears in this proof. Lean verifies it
symbolically for every nonnegative integer triple. The generated Lean
uses unbounded mathematical integers; the shipping TypeScript uses
`bigint`, not `number`. Normal machine resource limits still apply.

The command `pdd-kit tool lemmascript ready` checks the pinned backend and
builds the Lake package. PDD Kit's trust gate goes further than a build:
it checks that the relevant theorem is actually present and audits the
assumptions and generated artefacts.

## 7. Prove example answers from the spec alone

PDD Kit calls these proof-oriented tests **SPOTs**. The idea is to check
the specification as well as the implementation.

In [payout.test.ts](src/payout.test.ts):

```typescript
// pdd_spot: 80.8 cents is rounded down to 80 cents, not up.
//@ ensures \result === 80n
export function spotRoundDown(): bigint {
  return claimPayout(101n, 0n, 500000n);
}
test("spotRoundDown", () => assert.equal(spotRoundDown(), 80n));
```

Unlike a traditional test, this has a proof in
[payout.test.proof.lean](src/payout.test.proof.lean). The generated test
module treats the imported claim function as opaque and knows its contract
as `claimPayout_spec`. The proof of the exact answer uses that contract,
not the function body:

```lean
prove_correct spotRoundDown by
  velvet_vcgen [spotRoundDown] with expose_names
  all_goals
    unfold Pure.spotRoundDown
    have hs := claimPayout_spec 101 0 500000 (by decide) (by decide) (by decide)
    omega
```

This is an assurance that the specification itself forces the exact answer.
The actual implementation is checked separately and the Node test executes
it too.

The test import carries an explicit `// TRUSTED:` comment explaining
the call-site preconditions. LemmaScript 0.6.19 models these imported calls
as pure opaque terms rather than automatically enforcing their preconditions.
All calls here supply nonnegative integer literals; the positive proofs
prove those facts when applying the contract. PDD Kit's trust gate checks
that the imported function is actually proved in our other file and that
this precondition assumption is documented.

We prove five cases from the contract (at excess, normal reimbursement,
cap, rounding and exhausted limit) and challenge the specification with
four false answers. For example:

```typescript
// pdd_refute: rounds_up
//@ skip
//@ ensures \result === 81n
export function refuteRoundDown(): bigint {
  return claimPayout(101n, 0n, 500000n);
}
```

The special `pdd_refute` marker allows the deliberately false claim to be
skipped in the ordinary generated proof. The PDD Kit trust gate re-enables
it in a scratch copy and checks it is **not** proved. This isn't permission
to skip a real function's proof. Failure to prove a false SPOT is not on its
own a proof of its negation; our positive SPOT on the identical input
establishes the correct answer.

## 8. Test the real TypeScript

The proof-oriented tests also run on Node, along with separate edge
and implementation tests. Run:

```sh
npm run typecheck
npm test
```

There are eight runtime tests, including a brute-force oracle comparing
3,375 triples (each amount from 0 through 14 cents) and a sample whose
amount is greater than `Number.MAX_SAFE_INTEGER`. The oracle searches for
the greatest permitted whole-cent payout rather than invoking the
implementation formula twice.

That finite check is evidence about the real JavaScript execution, separate
from the symbolic proof. It also checks that the modeled integer arithmetic
matched the observed execution on those inputs.

## 9. Audit the proofs with PDD Kit

These are the real PDD Kit commands used in this example, not pseudocode:

```sh
pdd-kit tool lemmascript install
eval "$(pdd-kit tool env)"
pdd-kit tool lemmascript ready
pdd-kit tool lemmascript trust --report src/payout.ts src/payout.test.ts
```

The trust check builds the proofs first, verifies that each extracted
function has a proven generated contract, checks the axioms/assumptions and
refuted SPOTs, and refuses unsupported or unfaithful translation patterns,
undocumented trust and unchecked proof escapes.

To ship the check, generate the repository's gate with
`pdd-kit tool lemmascript trust-gate`. This writes the versioned files in
[.github/pdd-kit](../.github/pdd-kit/), including its Lean audit program and
locked translator dependencies. The example commits the generated artefacts
and runs them in [check.sh](check.sh), together with generated-file drift
checks and the Node tests. GitHub CI uses the same script.

No claim is made that a full PDD Kit automated spec-quality review or
mutation campaign has been performed. The audit and proof-oriented examples
are executable. This small tutorial uses the backend directly, transparently,
so the reader can see the actual verification commands.

## 10. Introduce a bug and let the proof catch it

For an illustration, change the **implementation** (not the formal
specification) from:

```typescript
const coveredCents = ((eligibleCents - excessCents) * 4n) / 5n;
```

to:

```typescript
const coveredCents = ((eligibleCents - excessCents) * 5n) / 5n;
```

The incorrect implementation now pays 100% of the eligible remainder,
subject to the cap. TypeScript's type checker still accepts it — the code
is well typed but the business rule is wrong.

To see the effect on the proof rather than stopping early on the runtime
tests or generated-file drift check, re-generate the Lean for the mutated
function, then build:

```sh
eval "$(pdd-kit tool env)"
lsc gen --backend=lean src/payout.ts
pdd-kit tool lemmascript ready
```

The conditional 80% upper-bound proof cannot be established by Lean.
For example, with eligible 10,000 cents, excess 1,000, and remaining limit
500,000 the mutant returns 9,000 rather than the promised 7,200. Restore the
original TypeScript and regenerate before running the full gate again.

For a larger project, PDD Kit also supplies the
`pdd-kit tool lemmascript mutate` and `spec-quality` commands for structured
mutation testing of specs and implementations. See
`pdd-kit tool lemmascript mutate --help`. This tutorial demonstrates a
targeted mutation instead of claiming a complete mutation score.

## 11. What is and is not proven?

Provided that the three inputs are nonnegative integers in a supported
TypeScript implementation, and the translation and proof toolchain are
correct, the symbolic proof establishes the exact payout for every such
triple. It does not place a small artificial bound on the eligible amount.

The `//@` annotations ship as comments only. Runtime callers still need to
validate untrusted input, determine whether a claim is covered, obtain the
actual excess and remaining limit, reserve the remaining limit atomically
across concurrent claims, and ensure payment idempotency. Those are separate
system properties (see the [Blood payment protocol](../blood-payment-protocol/TUTORIAL.md)
for a retry example).

The distinction between our approaches:

| Example | How correctness is checked |
|---|---|
| Blood | Exhaustively explores a finite protocol or implementation-model graph |
| Rattle | Specifies and proves properties using verification contracts and a logic/proof tool |
| TypeScript + PDD Kit | Guides specification review and translates annotated real TypeScript to symbolic Lean obligations; audits the checked proof and wires it into CI |

PDD Kit is a research prototype: the supported subset and trust checks
matter. Generated code matching and Lean's proof kernel are important
assurance measures, but they aren't a proof of the entire TypeScript runtime,
compiler, translator or claims system.
