# Review the insurance claim policy before proving it

**Illustrative policy — not a real insurance contract.** These are the
example's chosen business decisions. For an actual deployment, the product
owner must review and approve the rules.

## Inputs

All amounts are nonnegative integer minor currency units (cents).

| Input | Interpretation |
|---|---|
| Eligible claim amount | Amount already deemed eligible under the policy, before the excess |
| Excess | Member's fixed deductible for this claim |
| Remaining limit | Insurer's annual payout limit left before this claim |

The caller is responsible for validating the input and reading a trustworthy,
current remaining limit. The pure function cannot decide claim eligibility,
fetch policy terms or reserve the annual limit atomically.

## Decisions and intent examples

| Question | Chosen rule | Example (amounts in cents) |
|---|---|---|
| What happens at or below the excess? | No payout | Eligible 10,000, excess 10,000, limit 500,000 → 0 |
| How is co-insurance calculated? | Insurer pays 80% of the amount above the excess | Eligible 10,000, excess 1,000, limit 500,000 → 7,200 |
| When is the annual cap applied? | After calculating the reimbursement | Same claim, limit 5,000 → 5,000 |
| How are fractions of cents rounded? | Down to a whole cent | Eligible 101, excess 0, limit 500,000 → 80 (not 81) |
| What if the annual limit is exhausted? | No payout | Eligible 10,000, excess 1,000, limit 0 → 0 |
| Can a valid claim be underpaid? | No: pay the largest whole-cent amount allowed by both the rate and the cap | Normal claim → 7,200, not 7,199 |

The executable formal specification is the set of `//@ requires` and
`//@ ensures` clauses on [`claimPayout`](src/payout.ts). Positive and deliberately
false proof-oriented examples ([SPOTs and refuted SPOTs](src/payout.test.ts))
pin down these decisions. See [the walkthrough](TUTORIAL.md) for how the
clauses jointly specify an exact payout.

## Out of scope

Multiple claim submissions, duplicate payments, co-ordination of benefits,
claim eligibility/exclusions, policy renewals, per-service and lifetime
limits, currency exchange, taxes, payment execution, and concurrent
reservation of annual cover. This is a single calculation on supplied
inputs, not a proof of the complete claims system.
