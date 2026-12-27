import Half.TestLogGain
import Half.TestMassTail

/-! # The second moment under the flat cosine density

Integrate the square of d t cos t − (d−1) sin t against the density
with exponent d−2, so the endpoint never requires a tangent limit.
-/
namespace Halfspace.Two.Test
open Real intervalIntegral
open MeasureTheory (volume)
noncomputable section
variable {d a b : ℝ}

lemma flat_half (hd : 0 ≤ d) :
    (∫ t in (0:ℝ)..π/2, |cos t|^d) = π/2 * pm d := by
  have hs := integral_comp_sub_left (a := 0) (b := π/2) (fun t => |cos t|^d) π
  simp only [cos_pi_sub,abs_neg,sub_zero,show π-π/2 = π/2 by ring] at hs
  have hc := cos_rpow_cont hd
  rw [pm,← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π/2))
    (hc.intervalIntegrable (π/2) π),← hs]
  field_simp
  ring

private lemma flat_cross (hd : 3 < d) :
    d * (∫ t in (0:ℝ)..π/2, t * |cos t|^(d-2) * cos t * sin t) = π/2*pm d := by
  have h₁ := cos_rpow_cont (n := d) (by linarith)
  have h₂ := cos_rpow_cont (n := d-2) (by linarith)
  have h₃ : Continuous fun t => d * (t * |cos t|^(d-2) * cos t * sin t) := by fun_prop
  have he (t : ℝ) : HasDerivAt (fun x => x * |cos x|^d)
      (|cos t|^d - d * (t * |cos t|^(d-2) * cos t * sin t)) t := by
    refine ((hasDerivAt_id' t).mul (hasDerivAt_cos_rpow (by linarith : 1 < d) t)).congr_deriv ?_
    ring
  have h := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := π/2) (fun t _ => he t)
    ((h₁.sub h₃).intervalIntegrable _ _)
  rw [integral_sub (h₁.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
    integral_const_mul,flat_half (by linarith : 0 ≤ d),cos_pi_div_two,abs_zero,
    zero_rpow (by linarith : d ≠ 0)] at h
  linarith only [h]

lemma flat_second (hd : 3 < d) :
    (d-1)*(π/2 * pm d) ≤ d^2 * (∫ t in (0:ℝ)..π/2, t^2 * |cos t|^d) := by
  have h₁ := cos_rpow_cont (n := d) (by linarith)
  have h₂ := cos_rpow_cont (n := d-2) (by linarith)
  have h₃ : Continuous fun t => 2*(d-1)*d * (t * |cos t|^(d-2) * cos t * sin t) := by fun_prop
  have h₄ : Continuous fun t => (d-1)^2 * (|cos t|^(d-2) - |cos t|^d) := by fun_prop
  have h₅ : Continuous fun t => d^2 * (t^2 * |cos t|^d) := by fun_prop
  have h := integral_mono_on (μ := volume) (by positivity : (0:ℝ) ≤ π/2)
    ((h₃.sub h₄).intervalIntegrable _ _) (h₅.intervalIntegrable _ _) (fun t _ => by
      have hs := mul_nonneg (sq_nonneg (d*t*cos t - (d-1)*sin t))
        (show 0 ≤ |cos t|^(d-2) by positivity)
      rw [Pi.sub_apply,← cos_rpow_sub_two (by linarith : 1 < d) t]
      linear_combination hs + (d-1)^2*|cos t|^(d-2) * sin_sq_add_cos_sq t)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (h₃.intervalIntegrable _ _) (h₄.intervalIntegrable _ _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub (h₂.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
    flat_half (by linarith : 0 ≤ d-2),flat_half (by linarith : 0 ≤ d),
    mul_assoc (2*(d-1)) d,flat_cross hd] at h
  have he := pm_rec (by linarith : 1 < d-2)
  rw [sub_add_cancel,show d-2+1 = d-1 by ring] at he
  linarith only [h,congrArg (fun x => (d-1)*(π/2)*x) he]

lemma bell_second_tail (ha : 0 < a) (hb : a ≤ b) :
    (∫ t in a..b, t^2 * bell t) ≤ (a+1/a)*bell a := by
  have hd (t : ℝ) : HasDerivAt (fun x => x*bell x) (bell t-t^2*bell t) t := by
    refine ((hasDerivAt_id' t).mul (bell_deriv t)).congr_deriv ?_
    ring
  have hc : Continuous fun t : ℝ => t^2 * bell t := by fun_prop
  have h := integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => hd t)
    ((bell_cont.sub hc).intervalIntegrable _ _)
  rw [integral_sub (bell_cont.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [add_mul,one_div,← div_eq_inv_mul]
  linarith only [h,bell_tail ha hb,mul_nonneg (ha.le.trans hb) (bell_pos b).le]

end
end Halfspace.Two.Test
