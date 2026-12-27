import Half.SelBand
import Half.SelLimit

/-! # The bandlimited minorant of absolute value -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter Topology
noncomputable section

lemma taper_zero : Tendsto (fun s => s * taper s) (𝓝[>] 0) (𝓝 (1/π)) := by
  let f := fun s : ℝ => (1-s)*cos (π*s) / (π*sinc (π*s))
  have hf : ContinuousAt f 0 := by
    unfold f
    refine ContinuousAt.div (f := fun s : ℝ => (1-s)*cos (π*s)) (by fun_prop) (continuous_const.mul (continuous_sinc.comp
      (by fun_prop : Continuous (fun s : ℝ => π*s)))).continuousAt ?_
    change π*sinc (π*0) ≠ 0
    simp [pi_ne_zero]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (1/π)) :=
    (show f 0 = 1/π by simp [f]) ▸ hf.continuousWithinAt
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  unfold f taper
  rw [sinc_of_ne_zero (by positivity), ← mul_div_assoc, mul_div_mul_left _ _ pi_ne_zero,
    div_div_eq_mul_div]
  ring

lemma taper_boundary (x : ℝ) :
    Tendsto (fun s => taper s * (1-cos (2*π*x*s))) (𝓝[>] 0) (𝓝 0) := by
  let g := fun s : ℝ => 2*(π*x)*sinc (π*x*s)*sin (π*x*s)
  have hc : Continuous g := by
    unfold g
    exact (continuous_const.mul (continuous_sinc.comp (by fun_prop :
      Continuous (fun s : ℝ => π*x*s)))).mul (by fun_prop)
  have h := taper_zero.mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [show g 0 = 0 by simp [g], mul_zero] at h
  refine h.congr' ?_
  filter_upwards with s
  unfold g
  rw [show 2*π*x*s = 2*(π*x*s) by ring, cos_two_mul_eq_one_sub, sub_sub_cancel]
  by_cases h₀ : π*x*s = 0
  · simp [h₀]
  rw [sinc_of_ne_zero h₀]
  have he : π*x*s*(sin (π*x*s)/(π*x*s)) = sin (π*x*s) := mul_div_cancel₀ _ h₀
  linear_combination 2*taper s*sin (π*x*s)*he

theorem band_identity (x : ℝ) :
    (∫ s in Set.Ioo 0 1, weight s * (1-cos (2*π*x*s))) =
      4*(sin (π*x)/π)^2 + 2*x*response x := by
  let f := fun s => weight s * (1-cos (2*π*x*s))
  let g := fun s => -2/π * (taper s * (1-cos (2*π*x*s)))
  have hd (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt g (f s - 2*x*wave x s) s := by
    have h := ((hasDerivAt_id' s).const_mul (2*π*x)).cos.const_sub 1
    refine (((taper_deriv hs).mul h).const_mul (-2/π)).congr_deriv ?_
    unfold f wave
    field_simp
    ring
  have h₀ := (taper_boundary x).const_mul (-2/π)
  rw [mul_zero] at h₀
  have hb : Continuous (fun s : ℝ => 1-cos (2*π*x*s)) := by fun_prop
  have h₁ := (taper_one.mul ((hb.tendsto 1).mono_left nhdsWithin_le_nhds)).const_mul (-2/π)
  have hi : IntervalIntegrable (fun s => f s - 2*x*wave x s) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (band_integrable x).sub ((wave_integrable x).const_mul _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := g) (f' := fun s => f s - 2*x*wave x s) zero_lt_one hd hi h₀ h₁
  unfold f at he
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub (band_integrable x) ((wave_integrable x).const_mul _), integral_const_mul,
    sub_zero, mul_one] at he
  rw [response, ← sub_eq_iff_eq_add]
  refine he.trans ?_
  rw [mul_assoc 2 π x, cos_two_mul_eq_one_sub, sub_sub_cancel]
  ring

theorem minorant : Minorizes weight := by
  intro y
  let x := |y|/2
  let f := fun s => weight s * (1-cos (2*π*x*s))
  have he : (fun s => weight s * (1-cos (π*s*y))) = f := by
    funext s
    unfold f x
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h, show 2*π*(y/2)*s = π*s*y by ring]
    · rw [abs_of_nonpos h, show 2*π*(-y/2)*s = -(π*s*y) by ring, cos_neg]
  have hz (s : ℝ) (hs : s ∉ Set.Ioo (0:ℝ) 1) : f s = 0 := by
    unfold f
    rw [weight, ite_eq_right (show ¬(0 < s ∧ s < 1) from hs), zero_mul]
  rw [he]
  refine ⟨((band_integrable x).integrable_of_forall_notMem_eq_zero hz).integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun s hs => hz s (fun h => hs h.1)), ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  unfold f
  rw [band_identity, show |y| = 2*x by unfold x; ring]
  rcases (show 0 ≤ x from by unfold x; positivity).eq_or_lt with h|h
  · simp [← h]
  have hh := mul_le_mul_of_nonneg_left (response_le h) (by positivity : 0 ≤ 2*x)
  rw [mul_add, ← mul_div_assoc (2*x) (2*(sin (π*x)/π)^2) x, show 2*x*(2*(sin (π*x)/π)^2)/x = 4*(sin (π*x)/π)^2 by
    field_simp; ring] at hh
  linarith

end
end Halfspace.Two.Sel
