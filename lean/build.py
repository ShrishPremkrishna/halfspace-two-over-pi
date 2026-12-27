#!/usr/bin/env python3
"""build.py [File ...] : builds the given files (Half/Main, ...; without arguments all of Half/) and all they import, in the order of the imports.
REBUILD=1 ignores all previous output. SEED_FROM=path to another trusted .out can seed matching imports.
A file is skipped when its .olean in .out was made from the same source, the same imports and the same Lean. Fails at the first error or warning; prints the slowest files.
LEAN_PACKAGE_DIR=folder with the packages of lake-manifest.json (default .lake/packages). JOBS=n files at a time (1).
LEAN_THREADS and LEAN_MEMORY_MB optionally set per-process resource limits.
ONE_MODULE=1 requires imports to be built already."""
import concurrent.futures as cf, glob, hashlib, os, re, shutil, subprocess, sys, time
from pathlib import Path
from collections import defaultdict, deque
os.chdir(os.path.dirname(os.path.abspath(__file__)))
FLAGS = ["-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
tool = open("lean-toolchain").read().strip()
LEAN = os.path.expanduser("~/.elan/toolchains/" + tool.replace("/", "--").replace(":", "---") + "/bin/lean")
resources = []
os.environ.setdefault("LEAN_THREADS", "1")
for name, flag in (("LEAN_THREADS", "-j"), ("LEAN_MEMORY_MB", "-M")):
    if name in os.environ: resources.append(f"{flag}{int(os.environ[name])}")
packs = os.path.abspath(os.environ.get("LEAN_PACKAGE_DIR", ".lake/packages"))
if not glob.glob(packs + "/mathlib/.lake/build/lib/lean/Mathlib.olean"): sys.exit(f"FAIL: no compiled mathlib in {packs}")
path = ":".join([os.path.abspath(".out")] + sorted(d + ".lake/build/lib/lean" for d in glob.glob(packs + "/*/")))
base = tool + open("lake-manifest.json").read() + " ".join(FLAGS)
deps, stamp, order, active = {}, {}, [], set()
def visit(f):
    if f in stamp: return
    if f in active: sys.exit("FAIL: import cycle at " + f)
    active.add(f)
    if not os.path.exists(f + ".lean"): sys.exit(f"FAIL: {f}.lean is missing")
    s = open(f + ".lean").read()
    deps[f] = [d.replace(".", "/") for d in re.findall(r"^import (Half\.[\w.]+|Challenge)\s*$", s, re.M)]
    for d in deps[f]: visit(d)
    active.remove(f)
    stamp[f] = hashlib.sha256((base + s + "".join(stamp[d] for d in deps[f])).encode()).hexdigest(); order.append(f)
def read(p): return open(p).read() if os.path.exists(p) else ""
def run(f):
    if shutil.disk_usage(".").free < int(os.environ.get("MIN_FREE_GIB", "0")) * 2**30:
        return f, "disk guard", 0
    out = ".out/" + f; os.makedirs(os.path.dirname(out), exist_ok=True)
    for e in (".olean", ".stamp"):
        if os.path.exists(out + e): os.remove(out + e)
    clock = ["/usr/bin/time", "-l", "-o", out+".time"] if sys.platform == "darwin" else []
    cmd = clock + [LEAN, *resources, *FLAGS, "-o", out+".olean", f+".lean"]
    t = time.time()
    with open(out+".log","w") as stream:
        proc = subprocess.run(cmd, env=dict(os.environ, LEAN_PATH=path), stdin=subprocess.DEVNULL,
                              stdout=stream, stderr=subprocess.STDOUT)
    log = read(out + ".log")
    # Pass resource terminations through the scheduler. A failed proof
    # or an elaboration error must not trigger a resource retry.
    if proc.returncode in (-9, 137, 124) or (proc.returncode and
            re.search(r"(?:terminated by signal 9|killed: 9|out of memory)", log, re.I)):
        raise SystemExit(124 if proc.returncode == 124 else 137)
    sec = re.search(r"([\d.]+) real", read(out + ".time")); sec = float(sec[1]) if sec else time.time() - t
    bad = proc.returncode != 0 or not os.path.exists(out + ".olean") or (log.strip() if not re.search(r"/Audit\w*$", f) else re.search(r"error|warning|sorry", log))
    if bad: return f, log or "no output and no .olean", sec
    open(out + ".stamp", "w").write(stamp[f]); return f, "", sec
targets = [a.removesuffix(".lean") for a in sys.argv[1:]] or [a[:-5] for a in sorted(glob.glob("Half/*.lean"))]
sys.setrecursionlimit(10000)
for f in targets: visit(f)
def valid(directory, f):
    path = Path(directory) / f
    return (read(str(path)+".stamp") == stamp[f] and path.with_suffix(".olean").is_file()
            and path.with_suffix(".log").is_file()
            and (re.search(r"/Audit\w*$", f) or not path.with_suffix(".log").read_text().strip()))

def seed_file(src, dst):
    # Keep independent inodes on a shared APFS volume. Never hard-link a
    # cache entry that either checkout might later replace or truncate.
    if sys.platform == "darwin" and dst.suffix == ".olean" and not dst.exists():
        import ctypes
        clone = getattr(ctypes.CDLL(None), "clonefile", None)
        if clone and clone(bytes(src), bytes(dst), 0) == 0:
            return
    shutil.copyfile(src, dst)

done = set()
if not os.environ.get("REBUILD"):
    done = {f for f in order if valid(".out", f)}
    for seed in filter(None, os.environ.get("SEED_FROM", "").split(os.pathsep)):
        for f in order:
            if f in done or not valid(seed, f) or re.search(r"/Audit\w*$", f): continue
            if shutil.disk_usage(".").free < int(os.environ.get("MIN_FREE_GIB", "0")) * 2**30:
                sys.exit("FAIL: disk guard before seeding " + f)
            dest = Path(".out") / f
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.with_suffix(".stamp").unlink(missing_ok=True)
            for ext in (".olean", ".log", ".stamp"):
                seed_file((Path(seed)/f).with_suffix(ext), dest.with_suffix(ext))
            done.add(f)
if os.environ.get("ONE_MODULE") and set(order) - done - set(targets):
    sys.exit("FAIL: build prerequisites separately: " + " ".join(sorted(set(order) - done - set(targets))))
print(f"{len(order)} files, {len(done)} already built", flush=True)
times, fails, last = [], [], time.time()
waiting, users, ready = {}, defaultdict(list), deque()
for f in order:
    if f in done: continue
    waiting[f] = set(deps[f]) - done
    if not waiting[f]: ready.append(f)
    for d in waiting[f]: users[d].append(f)
t0 = last
jobs = int(os.environ.get("JOBS", 1))
with cf.ThreadPoolExecutor(jobs) as ex:
    run_ = {}
    while len(done) < len(order):
        while not fails and ready and len(run_) < jobs:
            f = ready.popleft()
            run_[ex.submit(run, f)] = f
        if not run_: break
        for r in cf.wait(run_, return_when=cf.FIRST_COMPLETED)[0]:
            del run_[r]; f, err, sec = r.result(); times.append((sec, f))
            if err: fails.append(f); print(f"== {f}\n{err[:4000]}", flush=True)
            else:
                done.add(f)
                for u in users[f]:
                    waiting[u].remove(f)
                    if not waiting[u]: ready.append(u)
        if time.time() - last > 60: last = time.time(); print(f"{len(done)} of {len(order)} files, {last - t0:.0f} s", flush=True)
if times:
    print(f"built {len(times)} files in {time.time() - t0:.0f} s; their times add up to {sum(t for t, _ in times):.0f} s; slowest: " + ", ".join(f"{f} {t:.0f}" for t, f in sorted(times)[-5:][::-1]))
if fails: sys.exit("FAIL: " + " ".join(fails))
if len(done) != len(order): sys.exit("FAIL: incomplete build")
