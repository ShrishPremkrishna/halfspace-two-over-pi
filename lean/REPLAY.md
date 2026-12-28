# Replaying the proof

## Build and evidence

Start with the [installation and build commands](README.md#check-the-proof).
Use the pinned dependencies. If they are already compiled, set
`LEAN_PACKAGE_DIR` to the absolute path of the directory containing
`mathlib` and its sibling packages. Leave `SEED_FROM` unset. A fresh
`./check.sh closed` rebuilds the project. `JOBS` limits the number of
compiler processes and `LEAN_THREADS` limits each process. To resume,
run `KEEP=1 ./check.sh closed` in the same checkout. The local cache in
`.out` uses source, option, import and version stamps. Use an empty
checkout for an independent build.

On December 26, 2026 a clean build on arm64 macOS reused only Lean and
the external packages. It regenerated the certificate families, compiled
2,930 files (834,417 lines) and passed the 182 ordinary and 12 closed
axiom checks. The [clean build table](replay/fresh.tsv) lists
the SHA-256 digests of all sources and objects, dependency stamps,
per-file wall times and memory measurements. All source and object
digests, stamps and both audit logs matched the first build. Object
hashes are measurements on that system and may depend on the platform.

Successful compiler times sum to 82,325.67 seconds (22.9 core-hours).
Elapsed time was about 5 hours 18 minutes including setup and scheduling.
Eight jobs stopped for low disk space. The run resumed from its own
completed files. The longest file took 411.76 seconds. FullRun127S1
used 5,220,001,704 bytes of physical memory. Objects totaled 2,084,044,800
bytes. The [first build table](replay/resources.tsv) reports the largest
footprint and time per file separately when several measurements existed.

## Recreate the finite certificates

The proof builds without this step. To reproduce the search, also install
a C++17 compiler and the C toolchain used by `leanc`. Run the following
commands from this directory in a fresh checkout with the dependencies
installed. Allow several extra GiB for staging, including a 330 MiB
witness stream. The scripts write into `.out`. Each `test` compares
the complete inventory and hashes with the supplied sources. Each
`install` action, if used in place of `test`, fills missing files and
refuses to overwrite a differing file. Lean checks the certificates
independently of the search programs.

Some generated source comments record the original generator paths.
The tree packer and large-block generator now live in `generate/`.
Their output retains those comments so that every source digest matches.

### Boxes

```bash
python3 build.py Half/BoxJoin
mkdir -p .out/box-files
bash replay/boxes/select_middle_sweep.sh . .out/box tools
bash replay/boxes/select_middle_sweep.sh . .out/box inputs
bash replay/boxes/select_middle_sweep.sh . .out/box validate
bash replay/boxes/select_middle_sweep.sh . .out/box emit .out/box-files
python3 replay/assemble.py test boxes .out/box-files
python3 build.py Half/SelGridReplay
```

The sweep regenerates 175 boxes plus the shared endpoint files. The six
files for 300_250 are retained from the original successful search. The
later search found a different potential, so both generation and assembly
explicitly preserve the first one. The grid join sorts by moment band,
lower head endpoint and lower moment endpoint, then supplies the box
explicitly to passed_of_check. The sweep's compiled evaluator is a search
filter only. The final import closure checks all Boolean results again.

### Trees

```bash
./replay/tree.sh tools
./replay/tree.sh low
./replay/tree.sh middle
./replay/tree.sh high
./replay/tree.sh pack
python3 replay/assemble.py test tree .out/tree-files
python3 build.py Half/TreeEnd
```

The three raw trees cover [.33,.55], [.55,.60] and [.60,.80]. The search
uses the fourth-moment exclusion only in the first. Including the two
cuts the packer counts 232,865 nodes. The committed caps700 is the projected
small contact data read by the search. The kernel verifies the actual table.

### Small blocks

```bash
./replay/list.sh scan
./replay/list.sh emit
python3 replay/assemble.py test list .out/list-files
python3 build.py Half/ListJoin
```

The scan classifies 23,892 rows. These comprise the 23,890 blocks in
Table 5 with mass at most 160 and the two exceptional blocks (3,3)
and (3,3,2), which the paper treats separately. The emitter checks its regenerated
ListPlan against the committed one before staging 187 chunks and their
join. The 29 remaining maximum-three rows are discharged by eventRows.
The generator also compares the regenerated sample with ListSample.
ListJoin assembles the three routing proofs without redoing their checks.


### Large blocks

[generate/](generate/) contains the generator, window selection,
compressed inputs and manifest. Use an empty staging directory.

```bash
python3 -B generate/generate.py .out/block-files
python3 replay/assemble.py test blocks .out/block-files
python3 build.py Half/FullReplay
```

The 94 row modules and 144 enumeration modules are all imported by
FullReplay, which must prove `Test.Full.replays : Replays`. The generated
files disable asynchronous elaboration. The source audit permits exactly
`set_option Elab.async false` on a line of its own in these files. The
exception applies only to files whose bytes match the manifest. Ten
additional modules split the four-odd cases across smaller mass intervals.
FullRun130–133 split the middle cases for weights 4, 5 and 6 into
smaller intervals of odd counts and recombine them with Covered.splitQ.

### Assembly and controls

```bash
python3 replay/assemble.py verify
KEEP=1 ./check.sh closed
```

Assembly checks the four manifests, the 176-box grid join and the
templates for Conclusion and AuditClosed. [FullBlocks](Half/FullBlocks.lean)
combines the small and large tables. [Final](Half/Final.lean) combines
the block bound, trees and grid with the analytic proof. Strictness uses
rationality of the Fourier weight and irrationality of π.

[Controls](replay/Controls.lean) checks a dropped row, a zeroed potential
entry and an empty block. It also proves the integer inequality for
majority on 1,001 bits. In this example the mean is zero and a coordinate
is pivotal precisely when the other 1,000 signs tie, giving weight
`1001 * (choose(1000,500) / 2^1000)^2 < .637`.

## Independent kernels

After the closed build, put `leanexport` from
[lean4export](https://github.com/leanprover/lean4export) and `nanoda_bin`
from [nanoda](https://github.com/ammkrn/nanoda_lib) on PATH.
The pinned Lean toolchain supplies `con-leche`. Reserve at least 2 GiB
extra disk for the exports and logs. The checkers load large proofs
into memory. Their memory requirements differ from those of Lean.

```bash
export JOBS=1 LEAN_THREADS=1
./second-kernel.sh closed targets
./second-kernel.sh closed export
./second-kernel.sh closed compare
./second-kernel.sh closed reject
./second-kernel.sh closed nanoda
```

The stages share files in `.out/second-closed`. The proof export includes
both roots and their dependencies. In verified mode con-leche accepted
the full export and matched the separate statement. Only the negative
control uses trusted mode, after checking a receipt for the verified
proof. It requires a type mismatch for the named target when 637/1000
replaces 2/π. A crash or unrelated failure does not count as rejection.
nanoda is asked to check the proof with exactly the three permitted axioms. It does
not perform the separate target comparison.

`./second-kernel.sh sample` tests a single decision and a changed
right-hand side. `./second-kernel.sh closed measure` measures a streamed
export without saving it. `./second-kernel.sh closed stream` sends that
export directly to nanoda. con-leche needs regular files.

## Recorded kernel runs

The toolchain is Lean 4.37.0-rc2, commit
`97c12b4b3a30da846df0acb6ea9bedffa21428ea`, arm64 macOS. lean4export
3.1.0 emitted format 3.1.0. The bundled con-leche executable does not
report a separate release number. Its embedded prelude identifies Lean
4.36.0. The exact executable hashes identify the builds used here.

| Program | SHA-256 of executable |
|---|---|
| leanexport | `748692e11022c0d73fc0d206631b47520efae6de8cd883c4f4f3ce86b592cd17` |
| con-leche, bundled with Lean 4.37.0-rc2 | `dc922ec3445aa87a3938adff9c4fa5c0c5bca06bc8efa3f18946a36d295f9545` |
| nanoda_bin 0.4.31 | `f3fcbe67999ab41acba0a24d8e979709d7fa8668bedaedcbc05d62a645915778` |

The solution is the entire transitive closure of `Halfspace.halfspace`
and `Halfspace.odonnell` from Half.Conclusion, including
`Halfspace.weight_gt_two_div_pi`. It contains 444,864 theorem records,
54,994 definitions, 1,199 inductive blocks, four quotient records, three
axioms and two opaque declarations. An inductive block counts once here.
The comparison target is exported from Challenge.lean in a separate
environment under the name `Halfspace.halfspace`. The changed target
replaces only `2 / π` by `637 / 1000`. Each target includes the statement
as an axiom to be justified by the solution.

| File | Declaration records | Bytes | SHA-256 |
|---|---:|---:|---|
| proof.ndjson | 501,066 | 1,421,538,321 | `ecea9aa2818c25134276efb8b7f23565d327d157aa8d217f77783956d3d5f260` |
| base.ndjson | 15,938 | 73,047,246 | `6b24f3af027cb1e3722a999d769bbe99d8f9bfb25b92511aa6187eaa4d4f0db2` |
| bad.ndjson | 7,388 | 33,177,178 | `5524a866a19417e09f6831687a52c9637e2394cd0c19511e56cf657e8f641a7c` |

The regular-file export took 116.84 s including hashing. Its digest
matched the earlier streaming measurement. Times in the following log
are wall seconds from job admission. Memory is the sampled peak
physical footprint across the job's processes, in GiB.

| Stage | Input | Workers | Seconds | Peak GiB | Result |
|---|---|---:|---:|---:|---|
| Export targets | Both statements | 1 | 26.70 | 0.83 | Both requested axiom records present |
| Export solution | Both theorem roots | 1 | 130.51 | 1.86 | Both requested theorem records present |
| con-leche (mode `verified`), first attempt | proof and base | 1 | 1,900.82 | 2.90 | Stopped manually to restart with six workers, exit 143, no verdict |
| con-leche (mode `verified`), second attempt | proof and base | 6 | 1,492.50 | 11.43 | Memory limit, exit 137, no verdict |
| con-leche (mode `verified`), third attempt | proof and base | 2 | 31,108.27 | 7.90 | Disk guard, exit 1, no verdict |
| nanoda, first attempt | proof | 1 | 31,096.20 | 10.99 | Disk guard, exit 1, no verdict |
| con-leche (mode `verified`), fourth attempt | proof and base | 1 | 32.76 | 1.02 | Stopped to change resource settings, exit 143, no verdict |
| nanoda, second attempt | proof | 1 | 20.62 | 2.64 | Stopped to change resource settings, exit 143, no verdict |
| nanoda, third attempt | proof | 1 | 7,207.63 | 11.81 | Memory limit, exit 137, no verdict |
| con-leche (mode `verified`), fifth attempt | proof and base | 4 | 20,245.50 | 14.50 | Accepted all 501,066 solution declarations and matched the separate statement |
| con-leche (mode `trusted`), negative control | proof and altered target | 1 | 63,237.65 | 4.56 | Rejected 637/1000 at Halfspace.halfspace with a type mismatch (checker exit 1) |

The six-worker comparison reached the 12 GiB memory limit. The last
one-second sample was 12,891,942,480 bytes. The peak in the table
comes from less frequent samples. The last progress report showed
65,043 of 501,066 records. On the next attempt con-leche reported
494,042 of 501,066 records after 31,076.1 seconds. At 02:08 PST on
December 27 the free-space guard stopped both this comparison and
the first nanoda run. Neither of those attempts returned a verdict. The exit
codes in these two rows are those of the guard.

We stopped two short retries to replace the free-space guard with a
pause on low disk. The third nanoda run reached its 12 GiB memory
limit (12,909,668,864 bytes at the last one-second sample). It
reported no declaration count or verdict.

On December 27, 2026, the fifth comparison finished in verified mode.
The checker reported 20,239.0 s through the proof and 20,240.4 s through
the separate target. It accepted 501,066 solution declarations and 15,938
target declarations and justified the one target axiom, Halfspace.halfspace,
by the solution. The verified receipt matches the SHA-256 values of
base.ndjson and proof.ndjson above. Both roots were checked. Only the
strict theorem had a separate comparison target.

On December 28, 2026, the negative control finished in trusted mode,
using the same proof file after validating the verified receipt.
The only change to the target was the replacement of 2/π by 637/1000.
After 63,235.6 seconds the checker rejected the target at fold position
7,388. It reported that the solution's Halfspace.halfspace has another
type. The checker exited with code 1 and the wrapper confirmed the
expected mismatch. Nanoda has given no verdict. See Section 10.2 of the
[paper](../paper/weight.pdf) for the status of the independent checks.
