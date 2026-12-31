#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

blood --version
blood pkg fetch --frozen
blood check --frozen
blood lint --frozen
# Re-execute the verifier, rather than returning cached test verdicts.
BLOOD_NO_VERDICT_CACHE=1 blood test --frozen --engine vm
