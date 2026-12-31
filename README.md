# Formal verification examples

Small, runnable proofs of concept of formal verification applied to real business logic, one language or tool per folder. Each example states its rules in a form a reviewer can read, proves that the code obeys them, and runs those checks in CI.

| Example | Language | What is proven |
|---|---|---|
| [`bend-payment-allocation`](bend-payment-allocation) | [Bend 2](https://github.com/bendlang/bend) | A pro-rata money split never loses or invents a cent, and keeps every share within a cent of exact. Edits that break either rule are blocked at commit. Includes a [tutorial](bend-payment-allocation/TUTORIAL.md) on Bend and the proofs. |
| [`rattle-securities-matching`](rattle-securities-matching) | [Rattle + AnTT](https://github.com/anthropics/rattle) | Two-slot price-time matching: independent business predicates, a mathematical model with proof terms, and Rattle contracts. [Walkthrough](rattle-securities-matching/TUTORIAL.md). Full Rattle proof gate not yet confirmed. |
| [`blood-payment-protocol`](blood-payment-protocol) | [Blood](https://blood-lang.org/) | Payment retries: exhaustive state exploration proves no double debit in the stable-key model; a re-keying bug yields a shortest counterexample. [Walkthrough](blood-payment-protocol/TUTORIAL.md). |
| [`blood-payment-refinement`](blood-payment-refinement) | [Blood](https://blood-lang.org/) | Payment capture and refund (Part 2): independent accounting specification, exhaustive state-and-response refinement, and two caught defects. [Walkthrough](blood-payment-refinement/TUTORIAL.md). |
| [`pdd-insurance-claims`](pdd-insurance-claims) | [TypeScript + PDD Kit](https://github.com/githubnext/pdd-kit) | An insurer reimburses the exact whole-cent amount after excess, 80% co-insurance and the remaining annual limit. LemmaScript/Lean contract proof and PDD Kit trust audit. [Walkthrough](pdd-insurance-claims/TUTORIAL.md). |

## Adding an example

Each example lives in its own folder and is self-contained:

- a `README.md` covering what is proven, how to run it, and what is *not* proven;
- a `check.sh` that runs everything CI runs, and exits non-zero on any failure;
- a workflow in `.github/workflows/<folder>.yml`, limited by `paths:` to its own folder;
- pinned toolchain versions, so a green run means the same thing next year.

## Licence

MIT; see [`LICENSE`](LICENSE). Vendored third-party files carry their own licence alongside them.
