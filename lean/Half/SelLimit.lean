import Half.SelShift

/-! # The limit of the shifted sine integral -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter Topology
noncomputable section

lemma cosine_decay {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo 0 1)) :
    Tendsto (fun w : ℝ => ∫ s in Set.Ioo 0 1, cos (2*π*s*w) * f s) atTop (𝓝 0) := by
  let g := (Set.Ioo (0:ℝ) 1).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have h := (Real.tendsto_integral_exp_smul_cocompact (fun s => (g s : ℂ))).mono_left
    (atTop_le_cocompact (α := ℝ))
  have hr := (Complex.continuous_re.tendsto 0).comp h
  rw [Complex.zero_re] at hr
  refine hr.congr fun w => ?_
  have hi : Integrable (fun s : ℝ => fourierChar (-(s*w)) • (g s : ℂ)) :=
    (Real.fourierIntegral_convergent_iff' (ContinuousLinearMap.mul ℝ ℝ) w).mpr hg.ofReal
  change RCLike.re (K := ℂ) (∫ s : ℝ, fourierChar (-(s*w)) • (g s : ℂ)) = _
  rw [← integral_re hi, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Circle.smul_def, fourierChar_apply, smul_eq_mul, RCLike.re_to_complex,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, mul_neg, cos_neg, ← mul_assoc]
  by_cases hs : s ∈ Set.Ioo (0:ℝ) 1 <;> simp [g, hs]

lemma response_lim (x : ℝ) :
    Tendsto (fun n : ℕ => response (x+n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+x/2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((cosine_decay (wave_integrable (x/2))).comp ht).const_mul 2
  have ha := h.add (tendsto_const_nhds (x := (1:ℝ)))
  rw [mul_zero, zero_add] at ha
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  conv_lhs => rhs; rw [← response_nat n hn]
  rw [← eq_sub_iff_add_eq]
  unfold response
  rw [← integral_sub (wave_integrable _) (wave_integrable _)]
  simp only [Function.comp_apply, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  simp only [wave]
  rw [← mul_sub, sin_sub_sin, show (2*π*(x+n)*s+2*π*n*s)/2 = 2*π*s*(n+x/2) by ring,
    show (2*π*(x+n)*s-2*π*n*s)/2 = 2*π*(x/2)*s by ring]
  ring

lemma response_le {x : ℝ} (hx : 0 < x) :
    response x + 2*(sin (π*x)/π)^2/x ≤ 1 := by
  let F := fun y => response y + 2*(sin (π*y)/π)^2/y
  have h (n : ℕ) : F x ≤ F (x+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (response_step (by positivity))
  have ht : Tendsto (fun n : ℕ => x+(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hu := (response_lim x).add (tendsto_const_nhds (x := 2*(sin (π*x)/π)^2) |>.div_atTop ht)
  rw [add_zero] at hu
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hu (Eventually.of_forall fun n => ?_)
  have hn := h n
  unfold F at hn
  rw [mul_add π x, mul_comm π (n:ℝ), sin_add_nat_mul_pi, mul_div_assoc ((-1:ℝ)^n),
    mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_sq, one_pow, one_pow, one_mul] at hn
  exact hn

end
end Halfspace.Two.Sel
