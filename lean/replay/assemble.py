"""Check generated source hashes before installing, then assemble the end."""
import argparse
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import sys

os.chdir(Path(__file__).resolve().parents[1])
half = Path('Half')


def require(ok, message):
    if not ok:
        sys.exit('FAIL: ' + str(message))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def manifest(key):
    path = Path('replay', key + '.sha256')
    if key == 'blocks':
        path = Path('generate/blocks.sha256')
    require(path.is_file(), f'{path} is not available yet')
    entries = {}
    for line in path.read_text().splitlines():
        code, name = line.split()
        require(re.fullmatch(r'[A-Za-z0-9_]+\.lean', name) and name not in entries, name)
        entries[name] = code
    require(entries, path)
    return entries


def check(key, stage=None, install=False):
    entries = manifest(key)
    if stage:
        expected = {n for n in entries if not n.startswith('Box300_250')}
        actual = {f.name for f in stage.glob('*.lean')}
        require(actual == expected, f'{stage}: inventory mismatch {sorted(actual ^ expected)[:8]}')
    new = []
    for name, code in entries.items():
        target = half / name
        src = stage / name if stage and not name.startswith('Box300_250') else target
        require(src.is_file() and digest(src) == code, src)
        if target.exists():
            require(digest(target) == code, f'{target} differs, refusing overwrite')
        else:
            new.append((src, target))
    if install:
        for src, target in new:
            with target.open('xb') as dest:
                with src.open('rb') as stream:
                    shutil.copyfileobj(stream, dest)
    print(f'{key}: {len(entries)} files match, {len(new) if install else 0} installed')


def grid():
    tsv = Path('replay/boxes/SelectMiddleGrid.tsv').read_text()
    rows = [tuple(map(int, line.split()[:4])) for line in tsv.splitlines()[1:]]
    ends = [60,80,100,120,140,160,190,220,250,280,290,300,310,320,330]
    rows.sort(key=lambda r: (next(u for u in ends if r[2] < u), r[0], r[2]))
    names = [f'{h}_{b}' for h,H,b,B in rows]
    require(len(set(names)) == len(names) == 176, 'bad grid')
    certs = {f'Box{x}.lean' for x in names}
    require(certs == {n for n in manifest('boxes') if re.fullmatch(r'Box\d+_\d+\.lean',n)},
            'incomplete box manifest')
    out = ['import Half.SelGridJoin'] + [f'import Half.Box{x}' for x in names]
    out += ['', 'namespace Halfspace.Two.Sel.Middle', 'open Certificates',
            'set_option maxHeartbeats 6000000', 'set_option maxRecDepth 100000',
            'theorem grid_checked : Grid.Checked :=', '  ⟨']
    out += [f'    Grid.passed_of_check (d := B{x}.box{x}) B{x}.checked,' for x in names]
    out += ['    True.intro⟩', 'end Halfspace.Two.Sel.Middle', '']
    return '\n'.join(out)


def emit(name, body, verify):
    p = half / (name + '.lean')
    if p.exists() or verify:
        require(p.is_file() and p.read_text() == body, p)
    else:
        with p.open('x') as stream:
            stream.write(body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['test','install','join','verify'])
    parser.add_argument('key', choices=['boxes','tree','list','blocks'], nargs='?')
    parser.add_argument('stage', nargs='?', type=Path)
    args = parser.parse_args()
    if args.action in ('test','install'):
        require(args.key and args.stage, 'specify family and stage directory')
        install = args.action == 'install'
        check(args.key, args.stage, install)
        if args.key == 'boxes':
            body = grid()
            if install:
                emit('SelGridReplay', body, False)
        return
    require(not args.key and not args.stage, 'join and verify take no other arguments')
    verify = args.action == 'verify'
    for family in ('boxes','tree','list','blocks'):
        check(family)
    require((half/'FullBlocks.lean').exists(), 'missing FullBlocks')
    emit('SelGridReplay', grid(), verify)
    for name in ('Conclusion','AuditClosed'):
        emit(name, Path('replay',name+'.lean.in').read_text(), verify)


if __name__ == '__main__':
    main()
