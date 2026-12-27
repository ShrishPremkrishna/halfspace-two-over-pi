import Half.TestCentral
import Half.Fourier

/-! # Tangent errors and a Gaussian bound beyond the first zero -/
namespace Halfspace.Two.Test
open Real
noncomputable section

private lemma tan_majorant {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1.10) :
    x ≤ tan x ∧ tan x ≤ x + 0.655*x^3 := by
  have hp : x < π/2 := by linarith [pi_gt_three]
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hp⟩
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc, div_le_iff₀ hc]
  constructor
  · linarith only [tan_quartic hx hp.le, mul_nonneg hc.le (pow_nonneg hx 3)]
  refine (sin_upper hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (cos_lower6 x)
    (show 0 ≤ x + 0.655*x^3 by positivity)))
  let y := x^2
  have hy : 0 ≤ y := sq_nonneg _
  have hy' : y ≤ 1.21 := by unfold y; nlinarith
  have h : 0 ≤ 0.655 - 1/3 - (0.655/2-1/30)*y +
      (0.655/24-1/720)*y^2 - 0.655/720*y^3 := by
    linarith only [hy', mul_le_mul_of_nonneg_right hy' (sq_nonneg y), sq_nonneg (y-1.21)]
  unfold y at h
  linarith only [mul_nonneg (pow_nonneg hx 3) h]

lemma tan_bounds {x : ℝ} (hb : |x| ≤ 1.10) :
    tan x ^ 2 ≤ x^2 + 5.5/3*x^4 ∧ (tan x - x)^2 ≤ 7/15*x^6 := by
  suffices ∀ y : ℝ, 0 ≤ y → y ≤ 1.10 →
      tan y ^ 2 ≤ y^2 + 5.5/3*y^4 ∧ (tan y - y)^2 ≤ 7/15*y^6 by
    rcases le_total 0 x with hx|hx
    · exact this x hx ((le_abs_self _).trans hb)
    have h := this (-x) (neg_nonneg.mpr hx) ((neg_le_abs _).trans hb)
    rw [tan_neg] at h
    constructor <;> linarith only [h.1,h.2]
  intro y hy hy'
  have ⟨h₁,h₂⟩ := tan_majorant hy hy'
  constructor
  · have h : y^2 ≤ 1.21 := by nlinarith
    linarith only [pow_le_pow_left₀ (hy.trans h₁) h₂ 2,
      mul_le_mul_of_nonneg_right h (show 0 ≤ y^4 by positivity), pow_nonneg hy 4]
  · linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h₁)
      (show tan y - y ≤ 0.655*y^3 by linarith) 2, pow_nonneg hy 6]

lemma gaussian_cos {x : ℝ} (hx : |x| ≤ 1.77) : |cos x| ≤ exp (-x^2/2) := by
  rcases le_total |x| (π/2) with h|h
  · have hp := cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp h).1 (abs_le.mp h).2
    rw [abs_of_nonneg hp]
    exact (cos_le_quartic' h).trans (exp_le_exp.mpr (sub_le_self _ (by positivity)))
  have hh : |cos x| ≤ 0.2 := by
    rw [← cos_abs, ← sub_zero (cos |x|), ← cos_pi_div_two]
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [pi_gt_d4]
  have ht : (1 - 1.57/64 : ℝ)^64 ≤ exp (-1.57) := by
    have he := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 - 1.57/64 : ℝ))
      (show 1-1.57/64 ≤ exp (-1.57/64) by linarith [add_one_le_exp (-1.57/64)]) 64
    rw [← exp_natCast_mul] at he
    rw [show (64 : ℕ) * (-1.57/64 : ℝ) = -1.57 by norm_num] at he
    exact he
  refine hh.trans (le_trans (by norm_num : (0.2:ℝ) ≤ (1-1.57/64)^64)
    (ht.trans (exp_le_exp.mpr ?_)))
  nlinarith [abs_le.mp hx]

end
end Halfspace.Two.Test
