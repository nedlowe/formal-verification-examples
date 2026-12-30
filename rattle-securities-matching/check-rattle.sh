#!/usr/bin/env bash
# Real Rattle proof gate. No skipping proofs or trusting .dev output.
set -euo pipefail
cd "$(dirname "$0")"
: "${RATTLE_REPO:?Set RATTLE_REPO to the pinned, bootstrapped anthropics/rattle checkout}"
upstream="$(realpath "$RATTLE_REPO")"
[[ "$(git -C "$upstream" rev-parse HEAD)" == "$(cat RATTLE_COMMIT)" ]] || { echo "Wrong Rattle revision" >&2; exit 1; }
[[ -x "$upstream/rattle/build/rattle" ]] || { echo "Bootstrap Rattle first (see README)" >&2; exit 1; }
mkdir -p toolchain
if [[ -e toolchain/rattle || -L toolchain/rattle ]]; then
  [[ "$(realpath toolchain/rattle)" == "$upstream/rattle" ]] || { echo "Wrong toolchain link: remove it before retrying" >&2; exit 1; }
else
  ln -s "$upstream/rattle" toolchain/rattle
fi
bazel build :securities_match
