#!/usr/bin/env bash
# A separate smoke test: compile the Rust-compatible subset of the exact
# Rattle implementation, dropping only this example's non-Rust annotations.
# This is NOT the Rattle proof gate.
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
python3 - "$work" <<'PY'
from pathlib import Path
import re, sys
src = Path("src/lib.rt").read_text()
# This filter intentionally accepts only the one-line contracts in this crate.
keep = []
for line in src.splitlines(keepends=True):
    s = line.strip()
    if s.startswith(("#![targets(", "#[total]")):
        continue
    if s.startswith(("requires ", "ensures ")):
        if not re.fullmatch(r"(?:requires|ensures)(?: [a-zA-Z_][a-zA-Z_0-9]*)? \{[^{}]*\}", s):
            raise ValueError(f"Unsupported contract: {s}")
        continue
    keep.append(line)
# Compile the source as written, not a separately maintained reimplementation.
Path(sys.argv[1], "matching.rs").write_text("".join(keep) + "\n" + Path("tests/behaviour.rs").read_text())
PY
"${RUSTC:-rustc}" --edition=2024 -C overflow-checks=yes --test "$work/matching.rs" -o "$work/matching"
"$work/matching"
