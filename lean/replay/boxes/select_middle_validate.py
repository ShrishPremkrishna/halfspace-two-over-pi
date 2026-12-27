"""Read select_middle_compact.cpp output. Emit the input of SelectMiddleValidate."""
from pathlib import Path
import sys
import re

def proposals(data):
    for part in data.split('def box')[1:]:
        name = part.split(' : BoxData')[0]
        rows = re.findall(r'((?:    let [^\n]*\n)*    ⟨\d+,\[[^\]]*\]⟩)',part)
        yield name,rows

def write_inputs(stats, pots):
    for line,(name,rows) in zip(stats,proposals(pots)):
        h,H,b,B,bound,n,*_ = map(int,line.split())
        assert name == f'{h}_{b}' and n == len(rows)
        print(h,H,b,B,bound,n)
        for row in rows:
            words = [int(x,0) for x in re.findall(r':= (\w+)',row)]
            start,refs = re.search(r'⟨(\d+),\[([^\]]+)\]',row).groups()
            refs = [int(x[1:]) for x in refs.split(',')]
            assert len(refs) == 30 and max(refs) < len(words)
            print(start,*refs)
            print(*words)

if __name__ == '__main__':
    write_inputs(Path(sys.argv[1]).read_text().splitlines(), Path(sys.argv[2]).read_text())
