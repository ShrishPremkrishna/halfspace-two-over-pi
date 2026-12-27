import Half.SelShape
import Half.SelTail

/-! # Sharp uniform envelope, attained at s = 1/2 -/

namespace Halfspace.Two.Sel
open Real
noncomputable section

def scaledBand (x : ℝ) := x^2*(π-x+sin x*cos x)/sin x^2

lemma scaledBand_deriv {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) π) :
    HasDerivAt scaledBand (2*x*shape x / sin x^3) x := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h := ((hasDerivAt_id' x).const_sub π).add ((hasDerivAt_sin x).mul (hasDerivAt_cos x))
  refine (((hasDerivAt_pow 2 x).mul h).div ((hasDerivAt_sin x).pow 2)
    (show sin x^2 ≠ 0 by positivity)).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, shape, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  linear_combination -x^2*sin x*sin_sq_add_cos_sq x

lemma scaledBand_max {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) π) :
    scaledBand x ≤ scaledBand (π/2) := by
  let D := fun y : ℝ => 2*y*shape y / sin y^3
  have hc : ContinuousOn scaledBand (Set.Ioo 0 π) :=
    fun _ h => (scaledBand_deriv h).continuousAt.continuousWithinAt
  rcases lt_trichotomy x (π/2) with h|h|h
  · have hsub : Set.Icc x (π/2) ⊆ Set.Ioo (0:ℝ) π :=
      Set.Icc_subset_Ioo hx.1 (by linarith [pi_pos])
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope scaledBand D h (hc.mono hsub)
      (fun _ h => scaledBand_deriv (hsub (Set.mem_Icc_of_Ioo h)))
    have hp := hx.1.trans hy.1
    have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [hy.2, pi_pos])
    have hn := shape_pos hp hy.2.le
    have hd : 0 ≤ D y := by unfold D; positivity
    rw [he, le_div_iff₀ (sub_pos.mpr h)] at hd
    linarith
  · rw [h]
  · have hsub : Set.Icc (π/2) x ⊆ Set.Ioo (0:ℝ) π :=
      Set.Icc_subset_Ioo pi_div_two_pos hx.2
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope scaledBand D h (hc.mono hsub)
      (fun _ h => scaledBand_deriv (hsub (Set.mem_Icc_of_Ioo h)))
    have hp := pi_div_two_pos.trans hy.1
    have hs := sin_pos_of_pos_of_lt_pi hp (hy.2.trans hx.2)
    have hn := shape_pos (sub_pos.mpr (hy.2.trans hx.2)) (by linarith [hy.1])
    rw [shape_reflect, neg_nonneg] at hn
    have hd : D y ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) (by positivity)
    rw [he, div_le_iff₀ (by linarith)] at hd
    linarith

theorem envelope : Envelope (1/4) := by
  intro s hs
  by_cases hu : s < 1
  · have h : π*s ∈ Set.Ioo (0:ℝ) π := ⟨by positivity, by nlinarith [pi_pos]⟩
    have he : weight s*s^2 = 2/π^3*scaledBand (π*s) := by
      rw [weight, ite_eq_left ⟨hs,hu⟩, show 2*π*s = 2*(π*s) by ring, sin_two_mul, scaledBand]
      generalize sin (π*s) = u
      generalize cos (π*s) = v
      by_cases h₀ : u = 0
      · simp [h₀]
      field_simp
    rw [he]
    refine (mul_le_mul_of_nonneg_left (scaledBand_max h) (by positivity : 0 ≤ 2/π^3)).trans_eq ?_
    rw [scaledBand, sin_pi_div_two, cos_pi_div_two]
    field_simp
    ring
  · rw [weight, ite_eq_right (show ¬(0<s ∧ s<1) from fun h => hu h.2)]
    norm_num

end
end Halfspace.Two.Sel
