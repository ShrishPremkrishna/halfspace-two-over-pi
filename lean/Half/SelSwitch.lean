import Half.SelChange

/-! # Change-of-cell estimates, Select (4.5) -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k w : Fin n → ℤ} {z : ℝ}

def dropCost (s : ℝ) := exp (-(π^2/2)*s)

lemma drop_anti {s t : ℝ} (h : s ≤ t) : dropCost t ≤ dropCost s :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by nlinarith [sq_nonneg π]))

lemma exp_logFactor {x : ℝ} (hx : |x| < 1/2) (m : ℕ) :
    exp (m * logFactor x) = exp (m * (π*x)^2 / 2) * cos (π*x)^m := by
  rw [logFactor, mul_add, exp_add, exp_natCast_mul, exp_log (half_cos_pos hx)]
  rw [mul_comm, mul_div_assoc]

lemma switch_cos {y : ℝ} (hy : |y-1| < 1/2) :
    cos (π*(y-1)) ≤ min 1 (π*(y-1/2)) := by
  refine le_min (cos_le_one _) ?_
  have hh : 0 < y-1/2 := by linarith [(abs_lt.mp hy).1]
  rw [show π*(y-1) = π*(y-1/2)-π/2 by ring, cos_sub_pi_div_two]
  exact sin_le (by positivity)

lemma switch_factor {y U X : ℝ} (hy : |y-1| < 1/2) (hu : y ≤ U) (m : ℕ) :
    exp (-(π^2/2)*(X+m*(1-2*y)) + m*logFactor (y-1)) ≤
      dropCost (X-m*U^2) * min 1 (π*(U-1/2))^m := by
  have hy₀ : 0 < y := by linarith [(abs_lt.mp hy).1]
  rw [exp_add, exp_logFactor hy m, ← mul_assoc, ← exp_add]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (half_cos_pos hy).le
    ((switch_cos hy).trans (by gcongr)) m) (pow_nonneg (half_cos_pos hy).le _) (exp_pos _).le
  unfold dropCost
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy₀.le hu 2)
    (show 0 ≤ (m:ℝ)*π^2 by positivity)]

theorem switch_bound {m : ℕ} {U : ℝ} (ha : dot a a = 1) (hp : 0 < product a z)
    (hk : nearest a z = k+w) (hm : 0 < mass w) (he : mass w = m)
    (hu : component a k w (z-score a k) ≤ U) :
    1/2 < U ∧ product a z ≤
      dropCost (radius a k^2 + (z-score a k)^2 - m*U^2) * min 1 (π*(U-1/2))^m := by
  obtain ⟨hy,hq⟩ := project_product hp hm
  rw [miss_component hk hm] at hy hq
  rw [dist_change ha hk hm, he] at hq
  exact ⟨by linarith [(abs_lt.mp hy).1], hq.trans (switch_factor hy hu m)⟩

theorem home_bound {p : ℝ} (ha : dot a a = 1) (hp : 0 < product a z)
    (hk : nearest a z = k) (hm : 2 ≤ mass w)
    (hl : p ≤ component a k w (z-score a k)) :
    product a z ≤ dropCost (radius a k^2 + (z-score a k)^2 + 3.289 * (max p 0)^4) := by
  obtain ⟨hy,hq⟩ := project_product hp (show 0 < mass w by linarith)
  have he : dot (miss a z) (vec w)/mass w = component a k w (z-score a k) := by
    have h : miss a z = residual a k + (z-score a k) • a := by
      rw [miss, hk, residual, sub_smul]
      abel
    rw [h, dot_add_left, dot_smul_left, add_div]
    rfl
  rw [he] at hy hq
  rw [distSq_split ha, hk, ← score, ← radius_sq ha] at hq
  refine hq.trans (exp_le_exp.mpr ?_)
  let t := component a k w (z-score a k)
  have ht : max p 0 ≤ |t| := max_le (hl.trans (le_abs_self _)) (abs_nonneg _)
  have hh := pow_le_pow_left₀ (le_max_right p 0) ht 4
  rw [Even.pow_abs (by decide : Even 4)] at hh
  have h₁ := mul_le_mul_of_nonneg_left (logFactor_quartic hy) (show 0 ≤ mass w by linarith)
  have h₂ : 3*3.289 ≤ π^2 := by nlinarith [pi_gt_d4]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ π^2*t^4 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hh (sq_nonneg π)
  have h₅ := mul_le_mul_of_nonneg_right hm (show 0 ≤ (π*t)^4 by positivity)
  unfold t at h₃ h₄ h₅
  linarith only [h₁, h₃, h₄, h₅]

end
end Halfspace.Two.Sel
