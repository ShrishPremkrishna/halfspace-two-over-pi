# Fourier weight on degrees 0 and 1

[Challenge.lean](Challenge.lean) states the result using only Mathlib.
For every dimension (including zero), every real vector and threshold,
and either fixed sign on the tie set, the sum of the squared constant
and linear Fourier coefficients exceeds 2/π.

[Half/Final.lean](Half/Final.lean) proves `Halfspace.weight_gt_two_div_pi`,
the weak bound `Halfspace.weight_ge_two_div_pi` and the threshold version
`Halfspace.odonnell`. [Compare.lean](replay/Compare.lean) applies the strict
theorem directly to the independent statement. [Half/Conclusion.lean](Half/Conclusion.lean)
names this conclusion `Halfspace.halfspace` for export. The [paper](../paper/weight.pdf)
and [index](../claims.md) connect the arguments to the declarations.

## Check the proof

Use a Unix shell with Bash, Git, Python 3.10 or later (standard library)
and [elan](https://github.com/leanprover/elan) in its default location.
The toolchain and Lake manifest pin Lean and Mathlib to v4.37.0-rc2.
From this directory run

```bash
lake exe cache get
JOBS=1 LEAN_THREADS=1 ./check.sh closed
```

All proof sources are included. The check verifies the certificate
inventories, scans the proof sources, compiles the project and checks
the axiom reports against [audit.txt](audit.txt). Expect the last line
`OK: unconditional Halfspace.halfspace, standard axioms`. The only axioms
reported for the result are `propext`, `Classical.choice` and `Quot.sound`.

On an arm64 Mac with an Apple M4 Pro and 24 GB of memory, the clean
rebuild took about 5 hours 18 minutes elapsed, including setup and
scheduling. Successful compiler times summed to 22.9 core-hours.
The build reused the installed toolchain and Mathlib dependencies.

For this platform the Lean release archive is 690 MB. The 9,165
compressed files of the pinned Mathlib cache total 480 MB. These
download sizes exclude the source repositories and Git history.
On disk the installed toolchain occupied about 3.3 GiB and the
dependency checkouts with their builds about 7.5 GiB. Allow additional
space for the downloaded archives, unpacking and project outputs.

The largest single compiler process reached 5.22 GB physical footprint
and peak RSS across the individual runs reached 7.96 GB. Plan for at
least 8 GiB available per worker and 3 GiB of free disk for project
outputs in addition to Lean and the Mathlib cache. More workers need
more memory. To resume your own interrupted build, prepend `KEEP=1`.
For a short test, run `./check.sh scan` and
`python3 build.py Half/Defs Challenge`. That test does not prove the theorem.

[REPLAY.md](REPLAY.md) gives the measurements, regeneration commands,
and controls. On December 27, 2026, `con-leche` (bundled with Lean 4.37.0-rc2) accepted all 501,066 declarations in the proof export in verified mode and matched the separate statement. On December 28 it rejected the altered target with 0.637 in trusted mode. `nanoda` has given no verdict.

The earlier
[small-coefficient](https://github.com/ShrishPremkrishna/halfspace-fourier-weight)
and [ties](https://github.com/ShrishPremkrishna/halfspace-ties) developments
supply parts of the cube, projection and slice arguments. Their adapted
sources are included here.
