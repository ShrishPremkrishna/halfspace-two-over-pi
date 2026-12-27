import Half.SelEnvelope
import Half.SelComparison

/-! # Gaussian price and central lower bound on the weight -/

namespace Halfspace.Two.Sel
open Real MeasureTheory
noncomputable section

lemma cos_fourth_upper {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1-x^2/2+x^4/24 := by
  have h := le_of_deriv_nonneg (f := fun t => 1-t^2/2+t^4/24-cos t)
    (f' := fun t => sin t-(t-t^3/6)) (b := x) (fun t => by
      refine ((((hasDerivAt_pow 2 t).div_const 2).const_sub 1 |>.add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)).congr_deriv ?_
      norm_num
      ring) (by simp) (fun _ ht _ => sub_nonneg.mpr (sin_ge_sub_cube ht)) x hx le_rfl
  exact sub_nonneg.mp h

lemma sin_fifth_upper {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x-x^3/6+x^5/120 := by
  have h := le_of_deriv_nonneg (f := fun t => t-t^3/6+t^5/120-sin t)
    (f' := fun t => 1-t^2/2+t^4/24-cos t) (b := x) (fun t => by
      refine ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)).congr_deriv ?_
      norm_num
      ring) (by simp) (fun _ ht _ => sub_nonneg.mpr (cos_fourth_upper ht)) x hx le_rfl
  exact sub_nonneg.mp h

lemma small_sq {s : ℝ} (hs : 0 < s) (hu : s ≤ 27/100) :
    (π*s)^2 ≤ 1 ∧ (π*s)^2 ≤ 6*s := by
  have h : π^2 ≤ 10 := by nlinarith [pi_lt_d4, pi_pos]
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg s)
  constructor <;> nlinarith

lemma weight_lower {s : ℝ} (hs : 0 < s) (hu : s ≤ 1/4) :
    reference 1 s ≤ weight s := by
  have hp := (band_sin (show s ∈ Set.Ioo (0:ℝ) 1 from ⟨hs, by linarith⟩)).2
  have hx : 0 < π*s := by positivity
  have hsq := (small_sq hs (by linarith)).1
  have hn : 1-(π*s)^2/6 ≤ 1-s+sin (2*π*s)/(2*π) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith [sin_ge_sub_cube (show 0 ≤ 2*π*s by positivity),
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ π*(π*s)^2)]
  have hsin : sin (π*s) ≤ π*s-(π*s)^3/8 := by
    linarith [sin_fifth_upper hx.le, mul_le_mul_of_nonneg_right hsq (pow_nonneg hx.le 3),
      pow_nonneg hx.le 3]
  have hh : sin (π*s)^2 ≤ (1-(π*s)^2/6)*(π*s)^2 := by
    refine (pow_le_pow_left₀ hp.le hsin 2).trans ?_
    linarith [mul_le_mul_of_nonneg_right hsq (pow_nonneg hx.le 4), pow_nonneg hx.le 4]
  rw [reference, mul_one, weight, ite_eq_left ⟨hs, by linarith⟩,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh, mul_le_mul_of_nonneg_right hn (sq_nonneg (π*s))]

lemma price_small {s : ℝ} (hs : 0 < s) (hu : s ≤ 27/100) :
    correction s ≤ 2/3 := by
  have hp := (band_sin (show s ∈ Set.Ioo (0:ℝ) 1 from ⟨hs, by linarith⟩)).2
  have hx : 0 < π*s := by positivity
  obtain ⟨hsq,hsq'⟩ := small_sq hs hu
  have hn : 1-s+sin (2*π*s)/(2*π) ≤ 1-(π*s)^4/12 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (π*s)^3)
    have h₂ := mul_le_mul_of_nonneg_right hsq' (by positivity : 0 ≤ π*(π*s)^2)
    linarith only [h₁, h₂, sin_fifth_upper (show 0 ≤ 2*π*s by positivity), pow_pos hx 3]
  have hh : (1-(π*s)^4/12)*(π*s)^2 ≤ (1+(π*s)^2/3)*sin (π*s)^2 := by
    have h₀ : 0 ≤ π*s-(π*s)^3/6 := by linarith [mul_le_mul_of_nonneg_right hsq hx.le]
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ (sin_ge_sub_cube hx.le) 2)
      (show 0 ≤ 1+(π*s)^2/3 by positivity)
    linarith only [hm, pow_nonneg hx.le 8]
  rw [correction, sub_le_iff_le_add, reference, mul_one, weight, ite_eq_left ⟨hs, by linarith⟩,
    show 2/3+2/(π*s)^2 = ((2/3)*(π*s)^2+2)/(π*s)^2 by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh, mul_le_mul_of_nonneg_right hn (sq_nonneg (π*s))]

theorem correction_le {s : ℝ} (hs : 0 < s) : correction s ≤ 2/3 := by
  rcases le_total s (27/100) with h|h
  · exact price_small hs h
  have hp : π^2 ≤ 99/10 := by nlinarith [pi_lt_d4, pi_pos]
  have hl : 20/99 ≤ 2/π^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [correction, reference, mul_one, mul_pow, show 2/(π^2*s^2) = 2/π^2/s^2 by ring, sub_le_iff_le_add]
  calc
    _ ≤ (1/4)/s^2 := (le_div_iff₀ (by positivity)).mpr (envelope s hs)
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
      nlinarith

end
end Halfspace.Two.Sel
