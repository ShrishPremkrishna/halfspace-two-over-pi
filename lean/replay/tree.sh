#!/bin/bash
# Run one stage at a time from the project. Only generates sources.
set -euo pipefail
cd "$(dirname "$0")/.."
d=.out/tree
unset TAIL EXPO
case "${1:-}" in
  tools)
    python3 generate/tree_export.py "$d"
    "${CXX:-c++}" -O3 -std=c++17 "$d/export.cpp" -o "$d/export"
    ;;
  low)    "$d/export" 33000 55000 60 300000 < "$d/caps700" > "$d/tree60" ;;
  middle) TAIL=.15 EXPO=.5 "$d/export" 55000 60000 100 50000 < "$d/caps700" > "$d/treeMiddle" ;;
  high)   TAIL=.15 EXPO=.5 "$d/export" 60000 80000 100 50000 < "$d/caps700" > "$d/treeHigh" ;;
  pack) python3 generate/tree_pack.py "$d" .out/tree-files ;;
  *) echo "expected tools, low, middle, high or pack" >&2; exit 2 ;;
esac
