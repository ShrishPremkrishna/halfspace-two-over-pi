"""Check the generated source inventory before starting kernel replay."""
from pathlib import Path
import csv
import re
import sys

def verify(out, lib):
    files = {p.stem:p for p in out.glob('Box*.lean')}
    with Path(__file__).with_name('SelectMiddleGrid.tsv').open() as stream:
        data = list(csv.DictReader(stream,delimiter='\t'))
    assert len(data) == 176
    used = set()
    def visit(name):
        if name in used:
            return
        if name not in files:
            assert name in {'BoxJoin','BoxGrid','BoxCreditJoin','BoxScan'}, name
            assert (lib / 'Half' / (name+'.lean')).is_file(), name
            return
        used.add(name)
        src = files[name].read_text()
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',src)
        for dep in re.findall(r'^import Half\.(Box\w+)$',src,re.M):
            visit(dep)
    assert files['BoxShared'].read_bytes() == (lib / 'Half/BoxShared.lean').read_bytes()
    total = 0
    for row in data:
        h,b,B,n,N,w,c = (int(row[k]) for k in ('hlo','blo','bhi','rows','N','step','threshold'))
        name = f'Box{h}_{b}'
        if name == 'Box300_250':
            assert name not in files and (lib/'Half/Box300_250.lean').is_file()
            continue
        assert name in files
        visit(name)
        assert f'theorem checked : check box{h}_{b} = true' in files[name].read_text()
        credit = files[name+'Credit'].read_text()
        assert credit.count('theorem pay') == (B-b+w-1)//w
        assert credit.count(f'@credit_fixed {N} ') == (B-b+w-1)//w
        assert f'theorem enough : budgets box{h}_{b} {c} = true' in credit
        pairs = set()
        for key,path in files.items():
            if key.startswith(name+'Edges'):
                pairs.update(re.findall(r'^theorem pair(\d+)_(\d+) ', path.read_text(), re.M))
        assert pairs == {(str(i),str(j)) for i in range(n) for j in range(n)}, name
        total += len(pairs)
    assert used == set(files), set(files)-used
    print(f'{len(used)} source files, {sum(p.stat().st_size for p in files.values())} bytes, '
          f'{total} row pairs in 175 new boxes. Existing 300_250 retained.')

if __name__ == '__main__':
    verify(Path(sys.argv[1]), Path(sys.argv[2]))
