#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

blood --version
# A fresh checkout lacks the workspace dependency receipt. Bootstrap it
# without --frozen, but reject any change to the committed dependency lock.
locked="$(mktemp)"
trap 'rm -f "$locked"' EXIT
cp package.lock "$locked"
blood pkg fetch
if ! cmp -s "$locked" package.lock; then
    echo "Dependency lock changed; refusing to verify with unpinned inputs." >&2
    exit 1
fi
blood pkg fetch --frozen
blood check --frozen
blood lint --frozen
# Re-execute the verifier, rather than returning cached test verdicts.
BLOOD_NO_VERDICT_CACHE=1 blood test --frozen --engine vm
