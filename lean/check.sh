#!/bin/bash
# Default: clean rebuild and audit all installed sources. KEEP=1 resumes.
# closed: also require the final certificate manifests and unconditional proof.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-closed}
case "$mode" in
  closed|scan) python3 replay/assemble.py verify ;;
  record|conditional|core|core-record) ;;
  *) echo 'Expected conditional, core, record, core-record closed or scan' >&2; exit 2 ;;
esac
if [ "${KEEP:-0}" != 1 ]; then export REBUILD=1; fi
python3 - <<'P' || exit 1
import glob, re, sys
from replay.assemble import digest, half, manifest
word = lambda w: re.compile(r"(?<![A-Za-z_])(?:" + w + r")(?![A-Za-z_])")
FORBIDDEN = word(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque|debug\.[A-Za-z]+|bv_decide|nativeDecide|[a-zA-Z.]*(?:reduceBool|reduceNat|ofReduceBool|ofReduceNat|trustCompiler)")
LANGUAGE = word(r"elab|elab_rules|by_elab|macro|macro_rules|syntax|notation3?|infix[lr]?|prefix|postfix|run_(?:cmd|meta|tac|elab)|initialize|d?simproc|csimp|addDecl[A-Za-z]*|modifyEnv|setEnv|instance|local|scoped|attribute|unexpander|delab")
OPTION = re.compile(r"set_option (?!(?:maxRecDepth|maxHeartbeats) )")
bad = []
blocks = manifest("blocks")
for f in sorted(glob.glob("Half/*.lean")) + ["Challenge.lean", "replay/Compare.lean", "replay/Controls.lean"]:
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), open(f).read(), flags=re.S)
    for i, l in enumerate(text.split("\n"), 1):
        l = l.split("--")[0]
        if re.search(r"\bimport\b", l) and not re.fullmatch(r"import (?:Init|Mathlib(?:\.\w+)*|Half\.\w+|Challenge)\s*",l):
            bad.append(f"FAIL: unsupported import: {f}:{i}: {l[:100]}")
        if f.startswith("Half/") and l.strip() == "import Challenge":
            bad.append(f"FAIL: target imported by proof: {f}:{i}")
        # Single-threaded elaboration in the generated block certificates.
        if l == "set_option Elab.async false" and f.startswith("Half/"):
            name = f.removeprefix("Half/")
            if name in blocks and digest(half/name) == blocks[name]:
                continue
        why = "forbidden word" if FORBIDDEN.search(l) or re.search(r"\+ *native|native *:=", l) else "changes the language" if LANGUAGE.search(l) else "option" if OPTION.search(l) else ""
        if why and not l.startswith("#print axioms"): bad.append(f"FAIL: {why}: {f}:{i}: {l.strip()[:200]}")
if bad: sys.exit("\n".join(bad))
P
echo "Source scan passed"
if [ "$mode" = scan ]; then exit 0; fi
case "$mode" in
  core|core-record) python3 build.py Half/Audit replay/Compare replay/Controls ;;
  *) python3 build.py Half/*.lean replay/Compare replay/Controls ;;
esac
python3 - "$mode" <<'PYTHON'
from pathlib import Path
import re, sys
def check(name, required):
    log = Path('.out/Half', name+'.log').read_text()
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    allowed = {'propext','Classical.choice','Quot.sound'}
    actual = {t:set(re.split(r',\s*',ax.strip())) for t,ax in entries}
    for t, ax in actual.items():
        if not ax <= allowed: sys.exit(f'FAIL: {t} uses {ax-allowed}')
    for t in required:
        if actual.get(t) != allowed: sys.exit('FAIL: absent or unexpected dependencies for '+t)
    print(f'{name}: {len(entries)} axiom reports checked')
required = ['Halfspace.Two.Sel.Middle.grid_checked','Halfspace.Two.Test.Full.replays',
            'Halfspace.Two.blocks_upperContacts']
required += ['Halfspace.Two.'+x for x in ('Trees.high_checked','Trees.root_checked',
                                         'concentrated_upperContacts','high_upperContacts')]
required += ['Halfspace.Two.Test.'+x for x in ('joined3','joined4','joined5','listComplete')]
required += ['Halfspace.'+x for x in ('weight_ge_two_div_pi','weight_gt_two_div_pi','odonnell')]
check('Audit', required)
if sys.argv[1] == 'closed':
    check('AuditClosed', ['Halfspace.'+x for x in ('halfspace','weight_ge_two_div_pi',
                                                  'weight_gt_two_div_pi','odonnell')])
PYTHON
if [ "$mode" = record ] || [ "$mode" = core-record ]; then cp .out/Half/Audit.log audit.txt; fi
diff -u audit.txt .out/Half/Audit.log
if [ "$mode" = closed ]; then
  echo "OK: unconditional Halfspace.halfspace, standard axioms"
else
  echo "OK: unconditional affine inequality and controls, standard axioms."
fi
