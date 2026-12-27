import Half.SelTransitions
import Half.SelEndPrice

/-! # Convex interpolation of the weight including its extension by zero -/

namespace Halfspace.Two.Sel.Middle
open Real Filter Topology
noncomputable section

def curvature (x : ℝ) := (π-x)*sin x^2 + 3*cos x*numerator x
def weightSlope (s : ℝ) := -4*numerator (π*s)/sin (π*s)^3

lemma numerator_deriv (x : ℝ) : HasDerivAt numerator (-(π-x)*sin x) x := by
  refine ((hasDerivAt_sin x).add (((hasDerivAt_id' x).const_sub π).mul (hasDerivAt_cos x))).congr_deriv ?_
  ring

lemma curvature_deriv (x : ℝ) : HasDerivAt curvature (-4*sin x*numerator x) x := by
  refine ((((hasDerivAt_id' x).const_sub π).mul ((hasDerivAt_sin x).pow 2)).add
    (((hasDerivAt_cos x).const_mul 3).mul (numerator_deriv x))).congr_deriv ?_
  simp only [numerator,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

lemma curvature_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) π) : 0 ≤ curvature x := by
  have hm : AntitoneOn curvature (Set.Icc 0 π) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (curvature_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (curvature_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(curvature_deriv t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sin_pos_of_pos_of_lt_pi ht.1 ht.2).le)
      (numerator_nonneg ht.1 ht.2)
  simpa [show curvature π = 0 by simp [curvature,numerator]] using
    hm hx (Set.right_mem_Icc.mpr pi_pos.le) hx.2

lemma weightSlope_deriv {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt weightSlope (4*π*curvature (π*s)/sin (π*s)^4) s := by
  have hp := (band_sin hs).2
  have h := (hasDerivAt_id' s).const_mul π
  refine ((((numerator_deriv (π*s)).comp s h).const_mul (-4)).div (h.sin.pow 3)
    (show sin (π*s)^3 ≠ 0 by positivity)).congr_deriv ?_
  simp only [curvature,mul_one,Function.comp_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

lemma weight_at_one : ContinuousAt Sel.weight 1 := by
  rw [ContinuousAt,show Sel.weight 1 = 0 by simp [Sel.weight]]
  have he : Continuous (fun s : ℝ => endPoly (1-s)) := by unfold endPoly; fun_prop
  refine squeeze_zero_norm' (a := fun s : ℝ => endPoly (1-s)) ?_ ?_
  · filter_upwards [lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1)] with s hs
    rw [norm_eq_abs,abs_of_nonneg (weight_nonneg _)]
    exact weight_end hs.le
  simpa [endPoly] using he.tendsto 1

theorem weight_convex : ConvexOn ℝ (Set.Ioc 0 1) Sel.weight := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc _ _) (f' := weightSlope)
    (f'' := fun s => 4*π*curvature (π*s)/sin (π*s)^4) ?_ ?_ ?_ ?_
  · intro s hs
    rcases hs.2.eq_or_lt with rfl|h
    · exact weight_at_one.continuousWithinAt
    exact (weight_deriv ⟨hs.1,h⟩).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun _ h => (weight_deriv h).hasDerivWithinAt
  · rw [interior_Ioc]
    exact fun _ h => (weightSlope_deriv h).hasDerivWithinAt
  · rw [interior_Ioc]
    intro s hs
    have hs' : π*s ∈ Set.Icc (0:ℝ) π :=
      ⟨mul_nonneg pi_pos.le hs.1.le,by nlinarith [pi_pos,hs.2]⟩
    exact div_nonneg (mul_nonneg (by positivity) (curvature_nonneg hs')) (by positivity)

lemma weight_tangent {s t : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (ht : 0 < t) :
    Sel.weight s + weightSlope s*(t-s) ≤ Sel.weight t := by
  have h (u : ℝ) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
      Sel.weight s + weightSlope s*(u-s) ≤ Sel.weight u := by
    have hs' : s ∈ Set.Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
    rcases lt_trichotomy s u with h|h|h
    · have he := weight_convex.le_slope_of_hasDerivAt hs' hu h (weight_deriv hs)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at he
      unfold weightSlope
      linarith only [he]
    · rw [h,sub_self,mul_zero,add_zero]
    · have he := weight_convex.slope_le_of_hasDerivAt hu hs' h (weight_deriv hs)
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at he
      unfold weightSlope
      linarith only [he]
  rcases le_total t 1 with hu|hu
  · exact h t ⟨ht,hu⟩
  have h₁ := h 1 ⟨by norm_num,le_rfl⟩
  have hx : 0 < π*s := mul_pos pi_pos hs.1
  have hy : π*s < π := by nlinarith [pi_pos,hs.2]
  have hn : weightSlope s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (numerator_nonneg hx hy))
    (pow_nonneg (band_sin hs).2.le _)
  rw [show Sel.weight 1 = 0 by simp [Sel.weight]] at h₁
  linarith only [h₁,mul_le_mul_of_nonpos_left hu hn,weight_nonneg t]

theorem kernel_chord {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1) :
    kernel Sel.weight 2.8 (u*x+v*y) ≤
      u*kernel Sel.weight 2.8 x + v*kernel Sel.weight 2.8 y := by
  unfold kernel
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let s := (u*x+v*y)/2.8
  by_cases hs : s ∈ Set.Ioo (0:ℝ) 1
  · have h₁ := mul_le_mul_of_nonneg_left (weight_tangent hs (by positivity : 0 < x/2.8)) hu
    have h₂ := mul_le_mul_of_nonneg_left (weight_tangent hs (by positivity : 0 < y/2.8)) hv
    have h₃ : u*(x/2.8-s)+v*(y/2.8-s) = 0 := by
      have hh : (u*x+v*y)/2.8 = s := rfl
      linear_combination -s*he + hh
    change Sel.weight s ≤ _
    linarith only [h₁,h₂,congrArg (fun t => weightSlope s*t) h₃,
      congrArg (fun t => Sel.weight s*t) he]
  · rw [show Sel.weight ((u*x+v*y)/2.8) = 0 from ite_eq_right hs]
    exact add_nonneg (mul_nonneg hu (weight_nonneg _)) (mul_nonneg hv (weight_nonneg _))

end
end Halfspace.Two.Sel.Middle
