import Half.MixedSupport

/-! # One two and four ones, by concentration of the four row magnitudes -/
namespace Halfspace.G
open Real Finset
noncomputable section
variable {q : ℕ}

def fourRow (v : Fin 1 → ℝ) (u : Fin 4 → ℝ) (i : Fin 4) :=
  v 0 + 2*u i - ∑ j, u j

private lemma four_ties (v : Fin 1 → ℝ) (u : Fin 4 → ℝ) (b : Fin q → ℝ) :
    tieAbs v u b = (∑ i, shifted b (fourRow v u i))/16 := by
  let g (x : Cube 1) (y : Cube 4) :=
    if value x y = 0 then shifted b (lin v x + lin u y) else 0
  let z : Cube 1 := fun _ => true
  have he : Ex (g (neg z)) = Ex (g z) := by
    rw [← Ex_equiv neg (g (neg z))]
    apply Ex_congr
    intro y
    simp only [g,value,total,lin_neg,← neg_add,shifted_neg,
      show 2 * -lin (fun _ => 1) z + -lin (fun _ => 1) y =
        -(2 * lin (fun _ => 1) z + lin (fun _ => 1) y) by ring, neg_eq_zero]
    rfl
  have hf : tieAbs v u b = Ex (g z) := by
    change Ex (fun x => Ex (g x)) = _
    rw [Ex_succ,ex_empty]
    have h1 : (Fin.cons true Fin.elim0 : Cube 1) = z := by funext i; fin_cases i; rfl
    have h2 : (Fin.cons false Fin.elim0 : Cube 1) = neg z := by funext i; fin_cases i; rfl
    rw [h1,h2,he]; ring
  rw [hf]
  simp only [Ex_succ,ex_empty]
  simp only [g,value,total,z,lin,Fin.sum_univ_succ,fourRow,Fin.cons_zero,Fin.cons_succ]
  norm_num [sg]
  ring_nf

private lemma four_norm (v : Fin 1 → ℝ) (u : Fin 4 → ℝ) (b : Fin q → ℝ)
    (g : Groups v u b) :
    (∑ i, fourRow v u i) = 4*δ v u ∧
    (∑ i, fourRow v u i ^ 2)/4 - δ v u ^ 2/2 + 2*(√(dot b b)/√2)^2 = 1 := by
  have he := g.unit
  have hp := g.perp
  rw [dot_self_eq,dot_self_eq u] at he
  rw [div_pow,sq_sqrt (dot_self_nonneg b),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [fourRow,δ,μ,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero] at he hp ⊢
  push_cast at hp he ⊢
  constructor
  · ring
  · linarith only [he,congrArg (fun z => z^2) hp]

lemma four_support : SlopeBound 1 4 0.095 := by
  intro q v u b g
  obtain ⟨hc,hn⟩ := four_norm v u b g
  have h := Two.four_rows _ _ _ (by positivity) hc hn
  have hh (i : Fin 4) : max (√(dot b b)/√2) |fourRow v u i| ≤ shifted b (fourRow v u i) := by
    apply max_le _ (shifted_abs _ _)
    refine le_trans ?_ (shifted_lower _ _)
    exact div_le_div_of_nonneg_right (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))) (by positivity)
  rw [four_ties]
  norm_num [offMean,twoMean,blockMean,sum_range_succ,Nat.choose,Real.sign]
  linarith only [h,sum_le_sum (s := univ) (fun i _ => hh i),neg_le_abs (δ v u)]

end
end Halfspace.G

namespace Halfspace.Two
open Real Finset

theorem mixed_one_four : MixedWin 1 4 := by
  apply mixed_radial (by decide) (by decide) (t := 0.6) (by norm_num [twoRadius]) G.four_support
  have hπ : 2/π ≤ (2:ℝ)/3.14159265 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20])
  rw [show G.twoMean 1 4 = 9/4 by norm_num [G.twoMean,G.blockMean,sum_range_succ,Nat.choose]]
  rw [sqrt_lt' (by norm_num)]
  push_cast
  linarith

end Halfspace.Two
