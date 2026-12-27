import Half.TestBernstein
import Half.TestCheck

/-! # One- and two-frequency minorants from BlocksShort §§7–9 -/
namespace Halfspace.Two.Test
open Real
noncomputable section

lemma simple_minorant (x : ℝ) : 1-cos x ≤ 0.725*|x| := by
  rw [← cos_abs x]
  by_cases h : |x| ≤ 2.8
  · have he : 0 ≤ singleGap |x| := by
      rcases le_total |x| 2.33 with h'|h'
      · exact singleGap0 (abs_nonneg x) h'
      · exact singleGap2330 h' h
    unfold singleGap at he
    linarith only [he,bound10 |x|]
  linarith only [h,neg_one_le_cos |x|]

private lemma reduce_pi (x : ℝ) :
    -cos x ≤ cos8 (x-3.14159) + 0.000006 := by
  have h := abs_cos_sub_cos_le (x-π) (x-3.14159)
  rw [cos_sub_pi, sub_sub_sub_cancel_left, abs_of_nonpos (by linarith [pi_gt_d6] : 3.14159 - π ≤ 0)] at h
  linarith only [(le_abs_self _).trans h, bound8 (x-3.14159), pi_lt_d6]

private lemma reduce_two_pi (x : ℝ) :
    -cos x ≤ -cos10 (x-6.28318) + 0.000006 := by
  have h := abs_cos_sub_cos_le (x-6.28318) (x-2*π)
  rw [cos_sub_two_pi, sub_sub_sub_cancel_left, abs_of_nonneg (by linarith [pi_gt_d6] : 0 ≤ 2*π - 6.28318)] at h
  linarith only [(le_abs_self _).trans h, bound10 (x-6.28318), pi_lt_d6]

private lemma positive_minorant {x : ℝ} (hx : 0 ≤ x) :
    1-cos (1.25*x) + 0.135*(1-cos (3.6*x)) ≤ 0.9412*x := by
  rcases le_total x 0.4 with h|h
  · linarith only [one_sub_sq_div_two_le_cos (x := 1.25*x),
      one_sub_sq_div_two_le_cos (x := 3.6*x), mul_le_mul_of_nonneg_right h hx, hx]
  rcases le_total x 1.8 with h'|h'
  · have he : 0 ≤ firstGap x := by
      rcases le_total x 1.028 with h₁|h₁
      · exact firstGap400 h h₁
      · exact firstGap1028 h₁ h'
    unfold firstGap at he
    linarith only [he, bound10 (1.25*x), reduce_pi (3.6*x)]
  rcases le_total x 2.42 with h''|h''
  · have he : 0 ≤ secondGap x := by
      rcases le_total x 2.22 with h₂|h₂
      · exact secondGap1800 h' h₂
      · exact secondGap2220 h₂ h''
    unfold secondGap at he
    linarith only [he, bound10 (1.25*x), reduce_two_pi (3.6*x)]
  linarith only [neg_one_le_cos (1.25*x), neg_one_le_cos (3.6*x), h'']

theorem minorant : Minorant := by
  intro x
  have he (a : ℝ) : cos (a*|x|) = cos (a*x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, cos_neg]
  simpa only [he] using positive_minorant (abs_nonneg x)

theorem light_checked {n : ℕ} {k : Fin n → ℤ} {g : Groups} {p : LightPlan}
    {δ η J K L z : ℝ} (hw : Matches (fun i => (k i).natAbs) g)
    (hc : lightGuard g p = true)
    (hs : Comparisons (p.z / (p.t : ℝ)) (p.y / (p.t : ℝ)) δ η J K L z)
    (he : Estimates (block fun i => (k i).natAbs) (p.y / (p.t : ℝ)) δ η J K L z) :
    Stable k 0.70 :=
  reflect_stable (light_test minorant (light_valid hw hc)
    (block_gap (hw.total.trans (of_decide_eq_true hc).1)) hs he)

end
end Halfspace.Two.Test
