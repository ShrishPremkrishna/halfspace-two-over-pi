import Half.SelKernel

/-! # A unit shift in the sine integral for Select §4.1

The correction to the sine integral increases under a unit shift.
This avoids an infinite partial fraction expansion. -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter Topology
noncomputable section

lemma band_sin {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    2*s*(1-s) ≤ sin (π*s) ∧ 0 < sin (π*s) := by
  have h₀ := hs.1
  have h₁ := hs.2
  refine ⟨?_, sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])⟩
  rcases le_total s (1/2) with h|h
  · have hh := le_sin_mul (x := 2*s) (by linarith) (by linarith)
    rw [show π/2*(2*s) = π*s by ring] at hh
    nlinarith [sq_nonneg s]
  · have hh := le_sin_mul (x := 2*(1-s)) (by linarith) (by linarith)
    rw [show π/2*(2*(1-s)) = π-π*s by ring, sin_pi_sub] at hh
    nlinarith [sq_nonneg (1-s)]

def taper (s : ℝ) := (1-s)*cos (π*s) / sin (π*s)

def wave (x s : ℝ) := 2 * taper s * sin (2*π*x*s)

def response (x : ℝ) := ∫ s in Set.Ioo 0 1, wave x s

lemma wave_integrable (x : ℝ) : IntegrableOn (wave x) (Set.Ioo 0 1) := by
  refine Integrable.mono' (g := fun _ => |2*π*x|) (integrableOn_const (by simp))
    (show Measurable (wave x) by unfold wave taper; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  obtain ⟨hb, hp⟩ := band_sin hs
  have hs₀ := hs.1
  have hs₁ : 0 < 1-s := sub_pos.mpr hs.2
  rw [wave, taper, norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hp,
    abs_of_pos hs₁, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * ((1-s)*1 / sin (π*s)) * |2*π*x*s| := by
      refine mul_le_mul ?_ abs_sin_le_abs (abs_nonneg _) (by positivity)
      gcongr
      exact abs_cos_le_one _
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos hs₀]
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (2*π*x))]

def tent (x s : ℝ) := 2*(1-s)*cos (2*π*x*s)

lemma tent_integrable (x : ℝ) : IntegrableOn (tent x) (Set.Ioo 0 1) :=
  (show Continuous (tent x) by unfold tent; fun_prop).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

lemma tent_integral {x : ℝ} (hx : 0 < x) :
    (∫ s in Set.Ioo 0 1, tent x s) = (sin (π*x)/π)^2 / x^2 := by
  let a := 2*π*x
  have ha : 0 < a := by unfold a; positivity
  let f := fun s => 2*(1-s)*sin (a*s)/a - 2*cos (a*s)/a^2
  have hd (s : ℝ) : HasDerivAt f (tent x s) s := by
    have h := (hasDerivAt_id' s).const_mul a
    refine (((((hasDerivAt_id' s).const_sub 1).const_mul 2).mul h.sin).div_const a |>.sub
      ((h.cos.const_mul 2).div_const (a^2))).congr_deriv ?_
    change _ = 2*(1-s)*cos (a*s)
    field_simp
    ring
  have hi : IntervalIntegrable (tent x) volume 0 1 :=
    (show Continuous (tent x) by unfold tent; fun_prop).intervalIntegrable _ _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
  simp only [f, a, mul_zero, sin_zero, cos_zero, mul_one, sub_self, zero_mul, zero_div]
  rw [mul_assoc 2 π x, cos_two_mul, show cos (π*x)^2 = 1 - sin (π*x)^2 by linarith [sin_sq_add_cos_sq (π*x)]]
  field_simp
  ring

lemma response_shift (x : ℝ) :
    response (x+1) - response x =
      (∫ s in Set.Ioo 0 1, tent x s) + ∫ s in Set.Ioo 0 1, tent (x+1) s := by
  rw [response, response, ← integral_sub (wave_integrable _) (wave_integrable _),
    ← integral_add (tent_integrable _) (tent_integrable _)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hp := (band_sin hs).2
  simp only [wave, taper, tent]
  rw [show 2*π*(x+1)*s = 2*π*x*s+2*(π*s) by ring, sin_add, cos_add,
    sin_two_mul, cos_two_mul]
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hp.ne']
  linear_combination 4*(1-s)*cos (π*s)*sin (2*π*x*s) * sin_sq_add_cos_sq (π*s)

lemma response_nat (n : ℕ) (hn : 0 < n) : response n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_succ]
    have h := response_shift (n:ℝ)
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · have ht : (∫ s in Set.Ioo 0 1, tent 0 s) = 1 := by
        simp only [tent, mul_zero, zero_mul, cos_zero, mul_one]
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
            (by exact continuous_const.intervalIntegrable _ _)
            (by exact continuous_id.intervalIntegrable _ _)]
        norm_num
      have hz : response 0 = 0 := by simp [response, wave]
      rw [Nat.cast_zero, hz, ht, zero_add, tent_integral zero_lt_one] at h
      simpa using h
    · rw [ih hp, tent_integral (by positivity), tent_integral (by positivity),
        mul_add, mul_one, sin_add_pi, mul_comm π (n : ℝ), sin_nat_mul_pi] at h
      simpa [sub_eq_zero] using h

lemma response_step {x : ℝ} (hx : 0 < x) :
    response x + 2*(sin (π*x)/π)^2/x ≤
      response (x+1) + 2*(sin (π*(x+1))/π)^2/(x+1) := by
  have h := response_shift x
  rw [tent_integral hx, tent_integral (by positivity), mul_add, mul_one, sin_add_pi,
    neg_div, neg_sq] at h
  rw [mul_add π x, mul_one, sin_add_pi, neg_div, neg_sq]
  have he : (sin (π*x)/π)^2 / x^2 + (sin (π*x)/π)^2 / (x+1)^2 +
      2*(sin (π*x)/π)^2/(x+1) - 2*(sin (π*x)/π)^2/x =
      (sin (π*x)/π)^2 / (x^2*(x+1)^2) := by field_simp; ring
  linarith [show 0 ≤ (sin (π*x)/π)^2 / (x^2*(x+1)^2) by positivity]

end
end Halfspace.Two.Sel
