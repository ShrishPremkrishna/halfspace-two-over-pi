import Half.TestMassInner

/-! # Gaussian tails for the merged mass -/
namespace Halfspace.Two.Test
open Real MeasureTheory Filter intervalIntegral
noncomputable section
variable {n : ℕ} {a b c : ℝ}

lemma bell_tail (ha : 0 < a) (hb : a ≤ b) :
    (∫ t in a..b, bell t) ≤ bell a/a := by
  let g := fun t : ℝ => t*bell t/a
  have hd (t : ℝ) : HasDerivAt (fun x => -(bell x/a)) (g t) t := by
    convert ((bell_deriv t).div_const a).neg using 1
    · unfold g; ring
  have hg := (by unfold g; fun_prop : Continuous g).intervalIntegrable (μ := volume) a b
  refine (integral_mono_on hb (bell_cont.intervalIntegrable _ _) hg ?_).trans ?_
  · intro t ht
    exact (le_div_iff₀ ha).mpr (by linarith only [mul_le_mul_of_nonneg_right ht.1 (bell_pos t).le])
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hg]
  linarith only [div_nonneg (bell_pos b).le ha.le]

lemma bell_lower (ha : 0 < a) : area - bell a/a ≤ ∫ x in (0:ℝ)..a, bell x := by
  have he : bell = fun x : ℝ => exp (-(1/2:ℝ)*x^2) := by
    funext x; unfold bell; congr 1; ring
  have hi : Integrable bell := he.symm ▸ integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have h₀ : (∫ x in Set.Ioi (0:ℝ), bell x) = area := by
    rw [he,integral_gaussian_Ioi,area]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    ring
  rw [h₀] at h
  rw [sub_le_iff_le_add]
  refine le_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [id_eq,← integral_add_adjacent_intervals (bell_cont.intervalIntegrable 0 a)
    (bell_cont.intervalIntegrable a b)]
  exact add_le_add le_rfl (bell_tail ha hb)

lemma bell_scaled (ha : 0 < a) (hb : a ≤ b) (hc : 0 < c) :
    (∫ t in a..b, bell (t*c)) ≤ bell (a*c)/(a*c*c) := by
  rw [integral_comp_mul_right bell hc.ne',smul_eq_mul,← div_eq_inv_mul,← div_div]
  exact div_le_div_of_nonneg_right (bell_tail (by positivity)
    (mul_le_mul_of_nonneg_right hb hc.le)) hc.le

lemma Retained.mass_tail {w : Fin n → ℝ} (h : Retained w c b) (ha : 0 < a)
    (hb : a ≤ b) (hc : 0 < c) (hw : dot w w = 1) :
    -(bell (a*c)/(a*c*c)) ≤ ∫ t in a..b, phi (t • w) := by
  rw [neg_le,← intervalIntegral.integral_neg]
  have hg : Continuous fun t => bell (t*c) := by fun_prop
  refine (integral_mono_on hb ((continuous_phi w).neg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) ?_).trans (bell_scaled ha hb hc)
  intro t ht
  have ht' := ha.le.trans ht.1
  have he := h.squared hc hw (le_refl (0:ℝ)) ((abs_of_nonneg ht').trans_le ht.2)
    (le_abs_self _)
  rw [zero_smul,add_zero,sub_zero,max_eq_right (mul_nonneg ht' hc.le)] at he
  exact (neg_le_abs _).trans ((distance_bound _).trans (exp_le_exp.mpr (by linarith only [he])))

end
end Halfspace.Two.Test
