import Half.SelShift

/-! # Elementary estimates and the primitive on the open band -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter Topology
noncomputable section

lemma weight_band {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    weight s = 2 * (2*π*(1-s) - sin (2*π*(1-s))) / (2*π) / sin (π*s)^2 := by
  rw [weight, ite_eq_left (show 0 < s ∧ s < 1 from hs), mul_sub (2*π) 1 s, mul_one, sin_two_pi_sub]
  congr 1
  field_simp
  ring

lemma weight_nonneg (s : ℝ) : 0 ≤ weight s := by
  by_cases hs : s ∈ Set.Ioo (0:ℝ) 1
  · rw [weight_band hs]
    have := sub_pos.mpr hs.2
    have := sub_nonneg.mpr (sin_le (show 0 ≤ 2*π*(1-s) by positivity))
    positivity
  · rw [weight, ite_eq_right (show ¬(0 < s ∧ s < 1) from hs)]

lemma band_coarse {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    weight s * s^2 ≤ π^2/3 := by
  obtain ⟨hb,hp⟩ := band_sin hs
  have h₀ := hs.1
  have h₁ := sub_pos.mpr hs.2
  rw [weight_band hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < sin (π*s)^2),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*π)]
  calc
    _ ≤ 2*((2*π*(1-s))^3/6)*s^2 := by
      gcongr
      linarith [sin_ge_sub_cube (by positivity : 0 ≤ 2*π*(1-s))]
    _ = π^2/3 * (2*s*(1-s))^2 * (2*π) * (1-s) := by ring
    _ ≤ π^2/3 * sin (π*s)^2 * (2*π) * 1 := by gcongr; linarith
    _ = _ := mul_one _

lemma measurable_weight : Measurable weight := by
  unfold weight
  exact Measurable.ite (show MeasurableSet (Set.Ioo (0:ℝ) 1) from measurableSet_Ioo)
    (by fun_prop) measurable_const

lemma band_integrable (x : ℝ) :
    IntegrableOn (fun s => weight s * (1-cos (2*π*x*s))) (Set.Ioo 0 1) := by
  refine Integrable.mono' (g := fun _ => π^2/3 * (2*(π*x)^2))
    (integrableOn_const (by simp))
    (measurable_weight.mul (by fun_prop : Measurable (fun s => 1-cos (2*π*x*s)))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hw := weight_nonneg s
  rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sub_nonneg.mpr (cos_le_one _))),
    show 2*π*x*s = 2*(π*x*s) by ring, cos_two_mul_eq_one_sub, sub_sub_cancel]
  calc
    _ ≤ weight s * (2*(π*x*s)^2) := by
      rw [← sq_abs, ← sq_abs (π*x*s)]
      gcongr _ * (_ * ?_ ^ 2)
      exact abs_sin_le_abs
    _ = weight s * s^2 * (2*(π*x)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (band_coarse hs) (by positivity)

lemma taper_deriv {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt taper (-(π/2)*weight s) s := by
  have hp := (band_sin hs).2
  have h := (hasDerivAt_id' s).const_mul π
  refine ((((hasDerivAt_id' s).const_sub 1).mul h.cos).div h.sin hp.ne').congr_deriv ?_
  rw [weight, ite_eq_left (show 0 < s ∧ s < 1 from hs),
    show 2*π*s = 2*(π*s) by ring, sin_two_mul]
  simp only [mul_one, Pi.mul_apply]
  generalize h₁ : sin (π*s) = u
  generalize h₂ : cos (π*s) = v
  have h₃ := sin_sq_add_cos_sq (π*s)
  rw [h₁,h₂] at h₃
  rw [h₁] at hp
  field_simp
  linear_combination -(1-s)*π*h₃

lemma taper_one : Tendsto taper (𝓝[<] 1) (𝓝 (-1/π)) := by
  let g := fun s : ℝ => cos (π*s) / (π*sinc (π*(1-s)))
  have hg : ContinuousAt g 1 := by
    unfold g
    refine ContinuousAt.div (by fun_prop) (continuous_const.mul (continuous_sinc.comp
      (by fun_prop : Continuous (fun s : ℝ => π*(1-s))))).continuousAt ?_
    change π*sinc (π*(1-1)) ≠ 0
    simp [pi_ne_zero]
  have h : Tendsto g (𝓝[<] 1) (𝓝 (-1/π)) :=
    (show g 1 = -1/π by simp [g]) ▸ hg.continuousWithinAt
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with s hs
  have h₁ := sub_pos.mpr hs.2
  unfold g taper
  rw [sinc_of_ne_zero (by positivity), mul_sub π, mul_one, sin_pi_sub,
    show π-π*s=π*(1-s) by ring, ← mul_div_assoc, mul_div_mul_left _ _ pi_ne_zero, div_div_eq_mul_div]
  ring

end
end Halfspace.Two.Sel
