"""Staged export and independent replay. Run via second-kernel.sh."""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile
import time

from assemble import require

two = 'Halfspace.Two.'
roots = {
    'closed': ('Conclusion', ['Halfspace.halfspace', 'Halfspace.odonnell']),
    'sample': ('BoxShared', [two + 'Sel.Middle.Certificates.flEq']),
    'join': ('Join', [two + 'affine', two + 'selection_eight_tenths']),
    'small': ('SelA', [two + 'small_upperContacts']),
    'middle': ('SelGridJoin', [two + 'Sel.Middle.Grid.middle']),
    'boxes': ('SelGridReplay', [two + 'Sel.Middle.grid_checked']),
    'trees': ('TreeEnd', [two + 'Trees.root_checked', two + 'high_upperContacts']),
    'list': ('ListJoin', [two + 'Test.joined' + str(i) for i in (3, 4, 5)]),
    'blocks': ('FullReplay', [two + 'Test.Full.replays']),
    'contacts': ('FullBlocks', [two + 'blocks_upperContacts']),
}
stages = ['all', 'targets', 'measure', 'export', 'compare', 'nanoda', 'stream', 'reject']
axioms = ['propext', 'Classical.choice', 'Quot.sound']


def guard():
    floor = int(os.environ.get('MIN_FREE_GIB', '0')) * 2**30
    require(shutil.disk_usage('.').free > floor + 256 * 2**20, 'disk guard')


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        while chunk := f.read(2**20):
            h.update(chunk)
    return h.hexdigest()


@contextmanager
def output(path):
    if path is None:
        yield None
        return
    tmp = path.with_suffix('.partial')
    try:
        with tmp.open('wb') as f:
            yield f
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def export(module, names, search, kind='thm', path=None, pipe=None):
    """Count, hash and verify requested roots even for a streamed export.

    leanexport can print a panic and emit a syntactically valid prefix.
    Decode only relevant name records in format 3, never the full DAG.
    """
    prefixes = {'.'.join(name.split('.')[:i]) for name in names
                for i in range(1, len(name.split('.'))+1)}
    seen = {0: ''}
    found = set()
    tag = b'{"' + kind.encode() + b'":'
    h, total, start = hashlib.sha256(), 0, time.monotonic()
    with output(path) as f, tempfile.TemporaryFile() as err, sp.Popen(['leanexport', module, '--', *names],
                                    env=dict(os.environ, LEAN_PATH=search),
                                    stdout=sp.PIPE, stderr=err) as proc:
        try:
            checkpoint = 0
            for line in proc.stdout:
                if total >= checkpoint:
                    guard()
                    checkpoint = total + 4 * 2**20
                h.update(line)
                total += len(line)
                if f:
                    f.write(line)
                if pipe:
                    pipe.write(line)
                if line.startswith(b'{"in":') and b'"str":' in line:
                    rec = json.loads(line)
                    field = rec['str']
                    if field['pre'] in seen:
                        prefix = seen[field['pre']]
                        name = prefix + ('.' if prefix else '') + field['str']
                        if name in prefixes:
                            seen[rec['in']] = name
                elif line.startswith(tag):
                    name = seen.get(json.loads(line)[kind]['name'])
                    if name in names:
                        found.add(name)
            code = proc.wait()
            err.seek(0)
            errors = err.read(2000)
            require(code == 0 and not errors, errors or 'export failed')
            require(found == set(names), f'missing {kind} roots: {set(names)-found}')
        finally:
            if proc.poll() is None:
                proc.kill()
    print(module, names, total, 'bytes', h.hexdigest(),
          round(time.monotonic()-start, 2), 's', flush=True)
    return h.hexdigest()


def targets(out, sample, search, theorem):
    if sample:
        src = '''import Half.BoxCheck
namespace Halfspace.Two.Sel.Middle.Certificates
def fl : Nat := 3907944
axiom flEq : floorLower = fl
end Halfspace.Two.Sel.Middle.Certificates
'''
        bad = src.replace('floorLower = fl', 'floorLower = fl + 1')
    else:
        src = Path('Challenge.lean').read_text().replace('namespace Challenge', 'namespace Halfspace')
        src = src.replace('end Challenge', 'end Halfspace').replace('def halfspace : Prop :=', 'axiom halfspace :')
        bad = src.replace('2 / π <', '637 / 1000 <')
    require(src != bad, 'unchanged negative control')
    for label, text in [('base', src), ('bad', bad)]:
        d = out / label
        d.mkdir(exist_ok=True)
        (d / 'Target.lean').write_text(text)
        sp.run(['lean', '-j1', '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3',
                '-o', d / 'Target.olean', d / 'Target.lean'],
               env=dict(os.environ, LEAN_PATH=search), check=True)
        export('Target', [theorem], str(d.resolve())+':'+search, 'axiom', out / (label+'.ndjson'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', choices=roots, nargs='?', default='closed')
    parser.add_argument('stage', choices=stages, nargs='?', default='all')
    args = parser.parse_args()
    guard()
    jobs = int(os.environ.get('JOBS', '1'))
    require(jobs >= 1, 'invalid JOBS')
    root, stage = args.root, args.stage
    module, names = roots[root]
    compare = root in ('sample', 'closed')
    require(compare or stage not in ('targets', 'reject'), 'no independent target for a fragment')
    pkgs = Path(os.environ.get('LEAN_PACKAGE_DIR', '.lake/packages')).resolve()
    libs = ':'.join(str(p/'.lake/build/lib/lean') for p in sorted(pkgs.iterdir()) if p.is_dir())
    lib = str(Path('.out').resolve()) + ':' + libs
    out = Path('.out', 'second-' + root)
    out.mkdir(exist_ok=True)
    proof = out / 'proof.ndjson'
    base = out / 'base.ndjson'
    bad = out / 'bad.ndjson'
    receipt = out / 'verified.json'
    meta = out / 'proof.json'
    stamp = Path('.out/Half', module+'.stamp').read_text()
    if compare and stage in ('all', 'targets'):
        targets(out, root == 'sample', lib if root == 'sample' else libs, names[0])
        (out / 'targets.json').write_text(json.dumps([sha(Path('Challenge.lean')), sha(base), sha(bad)]))
    if compare and stage in ('all', 'compare', 'reject'):
        require(json.loads((out / 'targets.json').read_text()) ==
                [sha(Path('Challenge.lean')), sha(base), sha(bad)], 'stale comparison exports')
    if stage in ('measure', 'all', 'export'):
        stored = stage != 'measure'
        digest = export('Half.'+module, names, lib, path=proof if stored else None)
        if stored:
            meta.write_text(json.dumps(dict(stamp=stamp, names=names, sha256=digest)))
    if stage in ('all', 'compare', 'nanoda', 'reject'):
        info = json.loads(meta.read_text())
        require(info == dict(stamp=stamp, names=names, sha256=sha(proof)), 'stale or changed export')
    checker = ['con-leche', f'--jobs={jobs}', '--progress=30s']
    print('checker workers:', jobs, flush=True)
    if stage in ('all', 'compare'):
        log = out / 'check.log'
        cmd = checker + (['--compare', base] if compare else []) + [proof]
        with log.open('w') as f:
            code = sp.call(cmd, stdout=f, stderr=sp.STDOUT)
        result = log.read_text()
        print(result, flush=True)
        require(code == 0 and '(--verified)' in result, 'con-leche failed')
        if compare:
            require(f'axiom {names[0]} justified by the solution' in result, 'no target match')
            receipt.write_text(json.dumps([sha(base), info['sha256']]))
    if stage in ('all', 'nanoda', 'stream'):
        config = dict(use_stdin=stage == 'stream', permitted_axioms=axioms,
                      unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                      print_success_message=True, pp_to_stdout=True, pp_declars=[],
                      num_threads=jobs, stack_size_bytes=256 * 2**20)
        path = out / 'nanoda.json'
        if stage != 'stream':
            config['export_file_path'] = str(proof.resolve())
        path.write_text(json.dumps(config))
        cmd = ['nanoda_bin', path]
        if stage == 'stream':
            with sp.Popen(cmd, stdin=sp.PIPE) as proc:
                try:
                    export('Half.'+module, names, lib, pipe=proc.stdin)
                    proc.stdin.close()
                    require(proc.wait() == 0, 'nanoda failed')
                finally:
                    if proc.poll() is None:
                        proc.kill()
        else:
            sp.run(cmd, check=True)
        print('nanoda accepted', names)
    if compare and stage in ('all', 'reject'):
        require(json.loads(receipt.read_text()) == [sha(base), info['sha256']], 'unverified control input')
        require(sha(bad) != sha(base), 'identical comparison exports')
        log = out / 'bad.log'
        with log.open('w') as f:
            code = sp.call(checker+['--trusted', '--compare', bad, proof], stdout=f, stderr=sp.STDOUT)
        result = log.read_text()
        print(result)
        require(code == 1 and f'axiom {names[0]} is not justified' in result and 'another type' in result,
                'expected a type mismatch on the changed statement')
    print('OK:', root, stage)


if __name__ == '__main__':
    main()
