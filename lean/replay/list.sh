#!/bin/bash
# Extract the small-row data in a private staging area. Never change the
# working library, even if the generator has diverged from the checked plan.
set -euo pipefail
cd "$(dirname "$0")/.."
lib=$PWD
d=.out/list-search
mkdir -p "$d"/{Half,.out} .out/list-files
cp Half/SelContacts.lean Half/TestShiftTables.lean "$d/Half/"
cd "$d"
case "${1:-}" in
  scan) python3 "$lib/replay/list.py" ;;
  emit)
    python3 "$lib/replay/list.py" sample
    cmp Half/ListSample.lean "$lib/Half/ListSample.lean"
    python3 "$lib/replay/list.py" files
    cmp Half/ListPlan.lean "$lib/Half/ListPlan.lean"
    cp Half/ListFile*.lean Half/ListJoin.lean "$lib/.out/list-files/"
    ;;
  *) echo "expected scan or emit" >&2; exit 2 ;;
esac
