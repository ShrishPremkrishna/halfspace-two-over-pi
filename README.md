# Every halfspace has Fourier weight more than 2/π on degrees 0 and 1

Shrish Premkrishna · December 27, 2026

[Paper (PDF)](paper/weight.pdf) · [LaTeX source](paper/weight.tex) · [Each statement and its Lean theorem](claims.md)

A halfspace is a function f(x) = sgn(a·x − s) on the cube {−1, 1}ⁿ, with one fixed sign, 1 or −1, on all ties a·x = s. Its Fourier weight on degrees 0 and 1 is (E f)² + ∑ (E f xᵢ)².

**Theorem.** For every n, all real coefficients a, every threshold s and either sign on ties, the weight is greater than 2/π.

AI systems found the proof, formalized it and wrote the paper. No person has checked it. The independent checker con-leche accepted the full proof export and matched the separate statement.

The inequality with ≥ is Conjecture 5.3 in O'Donnell's book *Analysis of Boolean Functions*, where it is called folklore. It is often attributed to Benjamini, Kalai and Schramm (1999), who conjectured in Remark 3.7 that among the weighted majorities with threshold zero the one with equal weights has the least sum of squared influences. The standard majority example in O’Donnell’s book (Chapters 2 and 5) gives weights tending to 2/π, so the constant is sharp.

**The proof in short.** Shift the threshold to remove ties without changing the function, make its negative one more coefficient and normalize to |a| = 1. If E|a·x| is at least √(2/π), the inequality is immediate. If it is smaller, then a is close to a multiple of an integer vector k with even sum (Lemma S). We have ∑kᵢ⁴ ≤ 8∑kᵢ² except for (3,3) and (3,3,2), up to signs, permutations and zeros. Near each listed vector we test against linear forms, using the points with k·x = 0 when they exist. This gives the bound for any number of remaining coefficients (Lemma B). Both lemmas hold in all dimensions at once and end in finite calculations.

**What it takes from others.** Near an integer vector: the test with two orthogonal forms, random matchings on ties and projections of Eriksson ([ARR-2026-3VQD8RRE3H8E6925](https://airr.science/papers/ARR-2026-3VQD8RRE3H8E6925/)), the inequality of Ivanisvili and Xie for the balanced slice ([arXiv:2605.05193](https://arxiv.org/abs/2605.05193)) and its version with free signs by Nichols ([paper](https://github.com/MostlySubsonic/rademacher-two-coordinate-profile)). Away from them: the extremal functions of Littmann and Carneiro ([arXiv:0809.4049](https://arxiv.org/abs/0809.4049)), the periodic correction to the first moment of Ky and Dang ([arXiv:2612.30196](https://arxiv.org/abs/2612.30196)) and Eriksson, the parity of nearby integer vectors, and trees of boxes in all dimensions with finite cosine minorants (Eriksson, Nichols). The nearest precedent of Lemma S is Theorem 2 of Eriksson's paper, which locates all vectors with E|a·x| ≤ 25/32. The introduction of the paper has the details.

**Our earlier papers.** The bound 2/π for small coefficients ([first paper](https://github.com/ShrishPremkrishna/halfspace-fourier-weight)), with an explicit cutoff and for halfspaces that agree with a majority up to its ties ([second paper](https://github.com/ShrishPremkrishna/halfspace-ties)), and the bound 63/100 for all halfspaces ([third paper](https://github.com/ShrishPremkrishna/halfspace-weight-63)).

**What is formal.** Lean's own kernel checked all 2,930 files in a clean rebuild, including the finite calculations. In `lean/Half/Final.lean`, `weight_ge_two_div_pi` proves the non-strict inequality, `weight_gt_two_div_pi` proves the strict inequality and `odonnell` gives the form in O’Donnell’s book. No numerical hypotheses remain. The [source index](claims.md) maps the steps of the proof to Lean.

Lean accepted the strict theorem directly as a proof of the separate statement in `lean/Challenge.lean`. The axiom reports in `lean/audit.txt` list only `propext`, `Classical.choice` and `Quot.sound` for all three theorems. In the [clean build](lean/README.md#check-the-proof) the compiler times summed to 22.9 core-hours. The largest single compilation used 5.2 GB of physical memory.

**Independent checks.** On December 27, 2026, `con-leche` (bundled with Lean 4.37.0-rc2) accepted all 501,066 declarations in the proof export in verified mode and matched the separate statement. On December 28 it rejected the altered target with 0.637 in trusted mode. `nanoda` has given no verdict. See Section 10.2 and the [replay log](lean/REPLAY.md).

**Provenance.** Anthropic Claude and OpenAI Codex also wrote the programs and searched the literature. The search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). `make check` checks examples, the block radii, the inventories of blocks, boxes, trees and files, and the reported timings, and looks up the declaration names of the source index in the Lean sources, in Python 3.10 or later without other packages. It needs the folder `lean` and fails without it. `make check LEAN=path` uses another copy of the packaged Lean folder. Some numerical comparisons use floating point. The formal proof is independent of this script.
