#!/usr/bin/env bash
# Default: both levels of proof. CI can explicitly select the lighter gate.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || (${1:-} != "" && ${1:-} != "--model-only") ]]; then
    echo "Usage: $0 [--model-only]" >&2
    exit 2
fi
./check-model.sh
./check-behaviour.sh
if [[ "${1:-}" == "--model-only" ]]; then
    echo "Model and behaviour checked; full Rattle proof NOT checked."
else
    ./check-rattle.sh
fi
