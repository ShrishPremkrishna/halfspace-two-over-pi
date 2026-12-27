"""Read-only comparison with another builder, including every transitive import.

Run python3 replay/inventory.py FAMILY OTHER_LEAN_DIRECTORY. Generated
files not installed here are compared to the pinned SHA-256 manifest.
An unfinished module fails only with --complete. A stale stamp always fails.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import re
from assemble import manifest, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=['boxes','tree','list','blocks'])
    parser.add_argument('other', type=Path)
    parser.add_argument('--complete', action='store_true', help='require every generated stamp')
    args = parser.parse_args()
    remote = args.other.resolve()
    for name in ['lean-toolchain', 'lake-manifest.json']:
        require(Path(name).read_bytes() == (remote/name).read_bytes(), name)
    flags = '-DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3'
    base = Path('lean-toolchain').read_text().strip() + Path('lake-manifest.json').read_text() + flags
    entries = manifest(args.family)
    stamps, ready, local, stale = {}, set(), set(), []

    def visit(name):
        if name in stamps:
            return stamps[name]
        src = Path('Half', name)
        buf = (remote/src).read_bytes()
        if name in entries:
            require(sha256(buf).hexdigest() == entries[name], f'manifest mismatch {name}')
        if src.is_file():
            require(src.read_bytes() == buf, f'source differs {name}')
            local.add(name)
        else:
            require(name in entries, f'missing shared dependency {name}')
        text = buf.decode()
        deps = re.findall(r'^import Half\.(\w+)\s*$', text, re.M)
        digest = sha256((base + text + ''.join(visit(d+'.lean') for d in deps)).encode()).hexdigest()
        stamps[name] = digest
        out = remote/'.out'/src
        token = out.with_suffix('.stamp')
        if token.exists():
            if token.read_text() != digest:
                stale.append(name)
                return digest
            require(out.with_suffix('.olean').is_file(), f'missing object {name}')
            log = out.with_suffix('.log')
            if log.exists() or name in entries:
                require(log.exists() and not log.read_text().strip(), f'missing or nonempty log {name}')
            ready.add(name)
        return digest

    for name in entries:
        visit(name)
    shared = set(stamps) - entries.keys()
    print(f'{args.family}: {len(entries)} manifest files, {len(shared)} shared imports, '
          f'{len(local)} identical local sources, {len(ready & entries.keys())} generated and '
          f'{len(ready & shared)} shared stamps match')
    require(not stale, f'{len(stale)} stale stamps, first ten: {stale[:10]}')
    if args.complete:
        missing = entries.keys() - ready
        require(not missing, f'{len(missing)} unfinished, first ten: {sorted(missing)[:10]}')
        size = sum((remote/'.out/Half'/n).with_suffix('.olean').stat().st_size for n in entries)
        print(f'{args.family}: {size} generated object bytes')


if __name__ == '__main__':
    main()
