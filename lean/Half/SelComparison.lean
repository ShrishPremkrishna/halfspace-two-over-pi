import Half.SelPrimitive
import Half.SelMinor
import Half.SelNormal

/-! # Zero mean of the kernel correction and unconditional comparison -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter Topology
noncomputable section

lemma correction_band_integrable : IntegrableOn correction (Set.Ioc 0 1) := by
  let f := fun s => primitive s + 4/3*s
  let g := fun s => correction s + 4/3
  have hd (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt f (g s) s := by
    refine ((primitive_deriv hs).add ((hasDerivAt_id' s).const_mul (4/3))).congr_deriv ?_
    simp [g]
  have hc : ContinuousOn f (Set.Ioo 0 1) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have he : ContinuousOn (extendFrom (Set.Ioo 0 1) f) (Set.Icc 0 1) :=
    continuousOn_Icc_extendFrom_Ioo hc
      (primitive_zero.add ((continuous_const.mul continuous_id :
        Continuous (fun s : ℝ => 4/3*s)).continuousWithinAt.tendsto))
      (primitive_one.add ((continuous_const.mul continuous_id :
        Continuous (fun s : ℝ => 4/3*s)).continuousWithinAt.tendsto))
  have hi : IntegrableOn g (Set.Ioc 0 1) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg he ?_ ?_
    · intro s hs
      refine (hd s hs).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using extendFrom_extends hc t ht
    · intro s hs
      unfold g
      linarith [correction_lower hs, hs.2]
  have hj := hi.sub (integrableOn_const (C := (4/3:ℝ)) (by simp))
  exact hj.congr_fun (fun s _ => by simp [g]) measurableSet_Ioc

lemma correction_band :
    (∫ s in Set.Ioc 0 1, correction s) = 2/π^2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (f := primitive) (f' := correction) (fun _ hs => primitive_deriv hs)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr correction_band_integrable)
    primitive_zero primitive_one
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  exact h.trans (by ring)

lemma correction_tail :
    IntegrableOn correction (Set.Ioi 1) ∧
    (∫ s in Set.Ioi 1, correction s) = -2/π^2 := by
  let f := fun s : ℝ => -2/π^2 * s^(-2:ℝ)
  have he : Set.EqOn correction f (Set.Ioi 1) := by
    intro s hs
    have hs' : 1 < s := hs
    unfold correction weight reference f
    rw [ite_eq_right (show ¬(0 < s ∧ s < 1) from fun h => (not_lt.mpr hs'.le) h.2),
      zero_sub, mul_one, mul_pow, rpow_neg (by linarith), rpow_two]
    ring
  have hi : IntegrableOn f (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) one_pos).const_mul _
  refine ⟨hi.congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  unfold f
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

theorem correction_mean :
    IntegrableOn correction (Set.Ioi 0) ∧ (∫ s in Set.Ioi 0, correction s) = 0 := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine ⟨correction_band_integrable.union correction_tail.1, ?_⟩
  rw [setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    correction_band_integrable correction_tail.1, correction_band, correction_tail.2]
  ring

theorem kernel_comparison {n : ℕ} (a : Fin n → ℝ) {T b : ℝ} (ht : 0 < T) (hb : 0 < b) :
    (∫ z in Set.Ioi 0, reference b z * (normal z - product a z) -
      (kernel weight T (b*z) - reference b z) * product a z) ≤ (F a - √(2/π)) / b^2 :=
  comparison_of_scalar minorant correction_mean.1 correction_mean.2 a ht hb

end
end Halfspace.Two.Sel
