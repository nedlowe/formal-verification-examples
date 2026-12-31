#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Check the pinned PDD Kit version (it pins lsc, Lean, Velvet and Mathlib).
test "$(pdd-kit --version)" = "pdd-kit 0.0.20"
npm ci --ignore-scripts --no-audit --no-fund
npm run typecheck
npm test

# Materialize the installed backend and local Lake dependency overrides.
pdd-kit tool lemmascript install
env_lines="$(pdd-kit tool env)"
test -n "$env_lines"
eval "$env_lines"
pdd-kit tool lemmascript trust-gate --check

# The proof must describe the current TypeScript, not a stale generated file.
lsc gen --backend=lean src/payout.ts
lsc gen --backend=lean src/payout.test.ts
git diff --exit-code -- src/payout.types.lean src/payout.def.lean src/payout.test.types.lean src/payout.test.def.lean

# The backend ready check builds the pinned Lake package. The generated
# PDD Kit trust gate rebuilds/audits the proofs, assumptions and false SPOTs.
pdd-kit tool lemmascript ready
cd ..
node .github/pdd-kit/trust-gate.mjs lemmascript pdd-insurance-claims/src/payout.ts pdd-insurance-claims/src/payout.test.ts
