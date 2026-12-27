import Half.SelCells

/-! # Reducing the weak tail to one-coordinate Gaussian sums -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ}

def offset (u z : ℝ) := z - (round (z * u) : ℝ) / u

lemma weighted_distSq (a : Fin n → ℝ) (z : ℝ) :
    distSq a z = ∑ i, a i ^ 2 * offset (a i) z ^ 2 := by
  rw [distSq, dot_self_eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec, nearest, offset]
  by_cases h : a i = 0
  · simp [h]
  rw [← mul_pow]
  congr 1
  field_simp

lemma weighted_gaussian (ha : dot a a = 1) (τ z : ℝ) :
    exp (-τ * distSq a z) ≤ ∑ i, a i ^ 2 * exp (-τ * offset (a i) z ^ 2) := by
  rw [dot_self_eq] at ha
  have h := convexOn_exp.map_sum_le (p := fun i => -τ * offset (a i) z ^ 2)
    (fun i _ => sq_nonneg (a i)) ha (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [weighted_distSq, mul_sum]
  convert h using 2
  exact sum_congr rfl fun _ _ => by ring

theorem far_pointwise (ha : dot a a = 1) {L τ z : ℝ}
    (ht : τ ≤ π ^ 2 / 2) (hL : L ^ 2 ≤ distSq a z) :
    |product a z| ≤ exp (-(π ^ 2 / 2 - τ) * L ^ 2) *
      ∑ i, a i ^ 2 * exp (-τ * offset (a i) z ^ 2) := by
  refine (gaussian a z).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (weighted_gaussian ha τ z) (exp_pos _).le))
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht)]

end
end Halfspace.Two.Sel
