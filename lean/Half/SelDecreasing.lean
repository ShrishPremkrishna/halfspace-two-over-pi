import Half.SelPrice

/-! # Monotonicity of the weight and its correction

The origin cell only uses πs ≤ .95. On this shorter interval, cubic
and quintic sine bounds suffice to compare the singular derivatives. -/

namespace Halfspace.Two.Sel.Middle
open Real Filter Topology
noncomputable section

def numerator (x : ℝ) := sin x + (π-x)*cos x

lemma numerator_nonneg {x : ℝ} (hx : 0 < x) (hu : x < π) : 0 ≤ numerator x := by
  have h := le_of_deriv_nonneg (f := fun t => sin t - t*cos t)
    (f' := fun t => t*sin t) (b := π) (fun t => by
      refine ((hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).congr_deriv ?_
      ring) (by simp) (fun _ ht hl => mul_nonneg ht (sin_nonneg_of_nonneg_of_le_pi ht hl))
    (π-x) (by linarith) (by linarith)
  simpa [numerator,sin_pi_sub,cos_pi_sub] using h

lemma numerator_lower {x : ℝ} (hx : 0 < x) (hu : x ≤ 0.95) :
    π*sin x^3 ≤ x^3*numerator x := by
  have hp : x ≤ π := by linarith [pi_gt_three]
  have hn : π*(1-x^2/2)+x^3/3 ≤ numerator x := by
    unfold numerator
    linarith only [sin_ge_sub_cube hx.le, mul_le_mul_of_nonneg_left
      (show 1-x^2/2 ≤ cos x from one_sub_sq_div_two_le_cos) (sub_nonneg.mpr hp)]
  let u := x^2/6-x^4/120
  have h0 : 0 ≤ u := by
    unfold u
    linarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith) (sq_nonneg x),sq_nonneg x]
  have h1 : u ≤ x^2/6 := sub_le_self _ (by positivity)
  have hs : sin x^3 ≤ x^3*(1-x^2/2+13*x^4/120) := by
    have hh : sin x ≤ x*(1-u) := by unfold u; linarith only [sin_fifth_upper hx.le]
    refine (pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hx.le hp) hh 3).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : u = x^2/6-x^4/120 := rfl
    linarith only [pow_le_pow_left₀ h0 h1 2, pow_nonneg h0 3,he]
  have hl : π*x ≤ 3 := by nlinarith [pi_lt_d2]
  linarith only [mul_le_mul_of_nonneg_left hn (pow_nonneg hx.le 3),
    mul_le_mul_of_nonneg_left hs pi_pos.le, mul_le_mul_of_nonneg_right hl (pow_nonneg hx.le 6),
    pow_nonneg hx.le 6]

lemma weight_deriv {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt weight (-4*numerator (π*s)/sin (π*s)^3) s := by
  have h := (hasDerivAt_id' s).const_mul π
  have hp := (band_sin hs).2
  have hh := ((((hasDerivAt_id' s).const_sub 1).add
    (((hasDerivAt_id' s).const_mul (2*π)).sin.div_const (2*π))).const_mul 2).div
    (h.sin.pow 2) (show sin (π*s)^2 ≠ 0 by positivity)
  refine (hh.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact ite_eq_left ht
  · simp only [Pi.pow_apply, Pi.add_apply, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      show 2*π*s = 2*(π*s) by ring, sin_two_mul, cos_two_mul_eq_one_sub, numerator]
    field_simp
    linear_combination -4*sin (π*s)*sin_sq_add_cos_sq (π*s)

theorem weight_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : weight t ≤ weight s := by
  by_cases ht : t < 1
  · have hm : AntitoneOn weight (Set.Ioo 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
        (fun _ h => (weight_deriv h).continuousAt.continuousWithinAt)
        (fun _ h => (weight_deriv (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have h := interior_subset hx
      rw [(weight_deriv h).deriv]
      have h₀ := h.1
      have hp := numerator_nonneg (show 0 < π*x by positivity)
        (by nlinarith [h.2,pi_pos])
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp) (pow_nonneg (band_sin h).2.le _)
    exact hm ⟨hs,hst.trans_lt ht⟩ ⟨hs.trans_le hst,ht⟩ hst
  rw [weight, ite_eq_right (show ¬(0 < t ∧ t < 1) from fun h => ht h.2)]
  exact weight_nonneg _

lemma correction_deriv {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt correction (-4*numerator (π*s)/sin (π*s)^3 + 4*π/(π*s)^3) s := by
  have h := hs.1
  have hd := (hasDerivAt_const s (2:ℝ)).div (((hasDerivAt_id' s).const_mul (π*1)).pow 2)
    (show (π*1*s)^2 ≠ 0 by positivity)
  refine ((weight_deriv hs).sub hd).congr_deriv ?_
  simp only [mul_one,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem correction_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : π*t ≤ 0.95) :
    correction t ≤ correction s := by
  have hu : t < 1 := by nlinarith [pi_gt_three,hs.trans_le hst]
  have sub : Set.Icc s t ⊆ Set.Ioo (0:ℝ) 1 := Set.Icc_subset_Ioo hs hu
  refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
    (fun _ h => (correction_deriv (sub h)).continuousAt.continuousWithinAt)
    (fun _ h => (correction_deriv (sub (interior_subset h))).differentiableAt.differentiableWithinAt) ?_
    (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
  intro x hx
  have h := interior_subset hx
  have hx₀ := hs.trans_le h.1
  have hp := (band_sin (sub h)).2
  rw [(correction_deriv (sub h)).deriv]
  have hh := numerator_lower (show 0 < π*x by positivity)
    ((mul_le_mul_of_nonneg_left h.2 pi_pos.le).trans ht)
  field_simp
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hh]

end
end Halfspace.Two.Sel.Middle
