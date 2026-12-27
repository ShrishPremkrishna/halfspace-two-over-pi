import Half.SelBand

/-! # Cancellation at the two ends of the open band -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter Topology
noncomputable section

def correction (s : ℝ) := weight s - reference 1 s

def primitive (s : ℝ) := 2/π * (1/(π*s) - taper s)

lemma primitive_deriv {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt primitive (correction s) s := by
  have h₀ := hs.1
  have h := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_id' s).const_mul π) (by positivity)
  refine ((h.sub (taper_deriv hs)).const_mul (2/π)).congr_deriv ?_
  unfold correction reference
  field_simp
  ring

lemma correction_lower {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    -(4/3)*s ≤ correction s := by
  have h₀ := hs.1
  have h₁ := sub_pos.mpr hs.2
  have hp := (band_sin hs).2
  let u := 2 * (1-s+sin (2*π*s)/(2*π))
  have hu : 0 ≤ u := by
    have hh := sin_le (show 0 ≤ 2*π*(1-s) by positivity)
    rw [mul_sub, mul_one, sin_two_pi_sub] at hh
    unfold u
    generalize sin (2*π*s) = z at hh ⊢
    field_simp
    linarith
  have hw : u / (π*s)^2 ≤ weight s := by
    rw [weight, ite_eq_left (show 0 < s ∧ s < 1 from hs)]
    refine div_le_div_of_nonneg_left hu (by positivity) ?_
    exact pow_le_pow_left₀ hp.le (sin_le (by positivity)) 2
  rw [correction, reference, mul_one]
  refine le_trans ?_ (sub_le_sub hw le_rfl)
  unfold u
  have hk := sin_ge_sub_cube (by positivity : 0 ≤ 2*π*s)
  generalize sin (2*π*s) = z at hk ⊢
  field_simp
  linarith

lemma rem_zero :
    Tendsto (fun s : ℝ => (sin (π*s)-π*s*cos (π*s))/(π*s)^2) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s : ℝ => π*s) ?_
    (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      (show Tendsto (fun s : ℝ => π*s) (𝓝 0) (𝓝 (π*0)) from
        (continuous_const.mul continuous_id).tendsto (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have ht : 0 < π*s := by positivity
  rw [norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht), div_le_iff₀ (sq_pos_of_pos ht)]
  have hc : 1 - (π*s)^2/2 ≤ cos (π*s) := one_sub_sq_div_two_le_cos
  apply abs_le.mpr
  constructor
  · nlinarith [sin_ge_sub_cube ht.le, mul_le_mul_of_nonneg_left (cos_le_one (π*s)) ht.le,
      pow_pos ht 3]
  · nlinarith [sin_le ht.le, mul_le_mul_of_nonneg_left hc ht.le, pow_pos ht 3]

lemma primitive_zero : Tendsto primitive (𝓝[>] 0) (𝓝 (2/π^2)) := by
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := (continuous_sinc.tendsto _).comp (hi.const_mul π)
  rw [mul_zero, sinc_zero] at h₁
  have h := (((hi.const_sub 1).mul (rem_zero.div h₁ one_ne_zero)).add_const (1/π)).const_mul (2/π)
  rw [zero_div, mul_zero, zero_add, show 2/π*(1/π) = 2/π^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with s hs
  have h₀ := hs.1
  have hp := (band_sin hs).2
  simp only [Pi.div_apply, Function.comp_apply, sinc_of_ne_zero (show π*s ≠ 0 by positivity), primitive, taper]
  generalize hu : sin (π*s) = u
  rw [hu] at hp
  field_simp
  ring

lemma primitive_one : Tendsto primitive (𝓝[<] 1) (𝓝 (4/π^2)) := by
  have h : ContinuousAt (fun s : ℝ => 1/(π*s)) 1 := by fun_prop (disch := simp [pi_ne_zero])
  have ht := ((h.continuousWithinAt (s := Set.Iio (1:ℝ))).tendsto.sub taper_one).const_mul (2/π)
  rw [mul_one, show 2/π*(1/π - -1/π) = 4/π^2 by ring] at ht
  exact ht

end
end Halfspace.Two.Sel
