"""Exercise grid order without any large numerical replay.

Use each installed box theorem for which a successful build is present.
For each remaining box use an explicit premise about arbitrary potentials.
The output is a test with an example, never the closed proof module.
"""
from pathlib import Path
from assemble import grid, half, require

rows = Path('replay/boxes/SelectMiddleGrid.tsv').read_text().splitlines()[1:]
body = grid()
body = body[body.index('  ⟨'):]
imports = ['import Half.SelGridJoin']
hyps = []
for row in rows:
    h,H,b,B = map(int, row.split()[:4])
    x = f'{h}_{b}'
    name = f'Box{x}'
    if (half / (name+'.lean')).is_file() and Path('.out/Half', name+'.stamp').is_file():
        imports.append('import Half.'+name)
    else:
        d = f'⟨{h},{H},{b},{B},p {h} {b}⟩'
        hyps.append(f'    (h{x} : check {d} = true)')
        body = body.replace(f'B{x}.box{x}) B{x}.checked',f'{d}) h{x}')
require(len(hyps) + len(imports) == 177, 'wrong sample size')
require(len(imports) > 1, 'build at least the retained Box300_250 first')
lines = imports + ['', 'namespace Halfspace.Two.Sel.Middle', 'open Certificates',
                   'set_option maxHeartbeats 6000000', 'set_option maxRecDepth 100000',
                   'example (p : Nat → Nat → List Pot)'] + hyps + ['    : Grid.Checked :=', body]
print(f'{len(imports)-1} real checks, {len(hyps)} hypotheses')
Path('.out/GridSample.lean').write_text('\n'.join(lines))
