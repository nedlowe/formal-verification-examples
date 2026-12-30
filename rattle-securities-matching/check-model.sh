#!/usr/bin/env bash
# Check precisely the AnTT specifications that the Rattle crate uses.
set -euo pipefail
cd "$(dirname "$0")"
: "${RATTLE_REPO:?Set RATTLE_REPO to the pinned anthropics/rattle checkout (repository root)}"
upstream="$(realpath "$RATTLE_REPO")"
pin="$(cat RATTLE_COMMIT)"
[[ "$(git -C "$upstream" rev-parse HEAD)" == "$pin" ]] || { echo "Wrong Rattle revision" >&2; exit 1; }
checker="${ANTT:-$upstream/antt/target/release/antt}"
checker="$(realpath "$checker")"
if [[ ! -x "$checker" ]]; then
  echo "Build AnTT first: (cd $upstream/antt && cargo build --release --locked -p antt)" >&2
  exit 1
fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir "$work/src"
cp specs/Lib.antt "$work/src/Lib.antt"
python3 - "$work" "$upstream" <<'PY'
import json, pathlib, sys
work, upstream = map(pathlib.Path, sys.argv[1:])
(work / "antt-project.json").write_text(json.dumps({
    "name": "matching",
    "mounts": {"std": str(upstream / "antt/lib"), "native": str(upstream / "antt/lib/native")},
    "native-extensions": ["nat"],
}))
PY
"$checker" check --no-cache "$work/src"
