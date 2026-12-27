import Half.SelLatticeSum
import Half.SelCentral

/-! # Uniform constants in the integrated Jensen bound -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Finset
noncomputable section

def cellCost (τ H : ℝ) :=
  √(π/τ)*(π^2/6) + (4*√(π/τ)/τ)*H^2*(π^4/90)

def zeroCost (τ H : ℝ) := 4*exp (-τ/(4*H^2))/(τ*H)

lemma cellCost_le {τ : ℝ} (ht : 0 < τ) (H : ℝ) :
    cellCost τ H ≤ (1+3*H^2/τ)*√(π/τ)*(π^2/6) := by
  have hp : π^2 ≤ 45/4 := by nlinarith [pi_lt_d2, pi_pos]
  have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2/45)*√(π/τ)*H^2*π^2/τ)
  unfold cellCost
  rw [add_mul, add_mul, one_mul]
  refine add_le_add le_rfl ?_
  convert hh using 1 <;> ring

lemma originCost_le {τ h H : ℝ} (ht : 0 < τ) (hh : 0 < h) (hH : h ≤ H)
    (hm : 2*H^2 ≤ τ) :
    originCost τ (1/(2*h)) ≤ h^4 * zeroCost τ H := by
  have hp := hh.trans_le hH
  have h₁ : H/h ≤ 1 + (-τ/(4*H^2) - -τ*(1/(2*h))^2) := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ H^2-h^2 by nlinarith),
      mul_nonneg (sq_nonneg H) (sq_nonneg (H-h))]
  rw [add_comm] at h₁
  have h₂ := h₁.trans (add_one_le_exp _)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at h₂
  unfold originCost zeroCost
  calc
    _ = (4*h^4/(τ*H)) * (H/h * exp (-τ*(1/(2*h))^2)) := by field_simp; norm_num
    _ ≤ (4*h^4/(τ*H)) * exp (-τ/(4*H^2)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

lemma lattice_total {τ R u H : ℝ} (ht : 0 < τ) (hR : 0 < R)
    (hu : 0 ≤ u) (hH : u ≤ H) :
    (∫ z in Set.Ioi R, u^2*lattice τ u z) ≤ u^4 * cellCost τ H + u^2*originCost τ R := by
  rw [integral_const_mul]
  rcases hu.eq_or_lt with rfl|hp
  · norm_num
  refine (mul_le_mul_of_nonneg_left (lattice_sum ht hR hp) (sq_nonneg u)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  unfold latticeCost cellCost
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hH 2)
    (by positivity : 0 ≤ 4*√(π/τ)/τ*u^4*(π^4/90))
  linarith only [hi]

variable {n : ℕ} {a : Fin n → ℝ}

def mixed (τ : ℝ) (a : Fin n → ℝ) (z : ℝ) :=
  ∑ i, a i^2*lattice τ (a i) z

lemma mixed_nonneg (τ : ℝ) (a : Fin n → ℝ) (z : ℝ) : 0 ≤ mixed τ a z := by
  unfold mixed lattice
  exact sum_nonneg fun _ _ => by positivity

lemma mixed_int {τ R : ℝ} (ht : 0 < τ) (hR : 0 < R) (a : Fin n → ℝ) :
    IntegrableOn (mixed τ a) (Set.Ioi R) :=
  integrable_finsetSum _ fun i _ => (lattice_int ht hR (a i)).const_mul (a i^2)

lemma mixed_total (ha : dot a a = 1) {τ R H : ℝ} (ht : 0 < τ) (hR : 0 < R)
    (h₀ : ∀ i, 0 ≤ a i) (hH : ∀ i, a i ≤ H) :
    (∫ z in Set.Ioi R, mixed τ a z) ≤ beta a * cellCost τ H + originCost τ R := by
  unfold mixed
  rw [integral_finsetSum _ (fun i _ => (lattice_int ht hR (a i)).const_mul (a i^2))]
  refine (sum_le_sum (s := univ) fun i _ => lattice_total ht hR (h₀ i) (hH i)).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← dot_self_eq, ha, one_mul, beta]

theorem mixed_bound (ha : dot a a = 1) {τ h H B : ℝ} (ht : 0 < τ) (hh : 0 < h)
    (hB : h ≤ B) (hm : 2*B^2 ≤ τ) (hb : h^4 ≤ beta a)
    (h₀ : ∀ i, 0 ≤ a i) (hH : ∀ i, a i ≤ H) :
    (∫ z in Set.Ioi (1/(2*h)), mixed τ a z) ≤ beta a * (cellCost τ H + zeroCost τ B) := by
  refine (mixed_total ha ht (by positivity) h₀ hH).trans ?_
  rw [mul_add]
  have := hh.trans_le hB
  exact add_le_add le_rfl ((originCost_le ht hh hB hm).trans
    (mul_le_mul_of_nonneg_right hb (by unfold zeroCost; positivity)))

end
end Halfspace.Two.Sel
