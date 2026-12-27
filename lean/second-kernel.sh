#!/bin/bash
# Run all checks by default. Pass a root and stage to split expensive runs.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/toolchains/$(sed 's|/|--|;s|:|---|' lean-toolchain)/bin:$PATH"
export LEAN_THREADS=${LEAN_THREADS:-1}
case "${1:-closed}" in
  sample) python3 build.py Half/BoxShared ;;
  closed) KEEP=1 ./check.sh closed ;;
  -h|--help) ;;
  *) KEEP=1 ./check.sh closed ;;
esac
exec python3 -B replay/kernels.py "$@"
