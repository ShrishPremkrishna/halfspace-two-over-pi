import Half.TestLowData

/-! # Uniform numerical tails when R ≤ 2.1 -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {a x y d L : ℝ}

lemma one_area : 1 ≤ area := by
  unfold area
  exact (le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_three])

lemma bell_53 : bell 5.3 ≤ 0.00000081 := by
  have he := upperExp_valid (by decide : (0:ℤ) ≤ 28090000000000)
  have hu : upperExp 28090000000000 ≤ 810000 := by decide +kernel
  rw [show pico 28090000000000 = (5.3:ℝ)^2 by norm_num [pico]] at he
  refine he.trans ?_
  unfold pico
  linarith only [show (upperExp 28090000000000:ℝ) ≤ 810000 by exact_mod_cast hu]

lemma short_tail (hy : 5.3 ≤ y) : y*bell y ≤ 0.0000043 := by
  refine (bell_weight_anti (by norm_num : (1:ℝ) ≤ 5.3) hy).trans ?_
  linarith only [bell_53]

lemma low_bell_tail (hy : 5.3 ≤ y) : bell y / y ≤ 0.0000002 := by
  rw [div_le_iff₀ (by linarith)]
  linarith only [(bell_anti (by norm_num) hy).trans bell_53,hy]

lemma long_tail_cost (hy : 5.3 ≤ y) (hx : √d ≤ y^2) :
    3.44*√d*(bell y/y) ≤ 0.00002*area := by
  have hp : 0 < y := by linarith
  have he := mul_le_mul_of_nonneg_right hx (show 0 ≤ bell y/y by have := bell_pos y; positivity)
  rw [show y^2*(bell y/y) = y*bell y by field_simp] at he
  linarith only [he,short_tail hy,one_area]

lemma long_sin_cost (hd : 0 < d) (ha : 0 < a) (hu : a ≤ 1)
    (hy : 5.3 ≤ a*(0.79*√d)) (hx : √d ≤ (a*(0.79*√d))^2) :
    √d * (bell (a*(0.79*√d))/(a*(0.79*√d)*(0.79*√d))/sin a^2) ≤ 0.00002*area := by
  let y := a*(0.79*√d)
  have hp : 0 < y := by unfold y; positivity
  have hs : 0.79*a ≤ sin a := by
    have hh : a^3 ≤ a := by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
    linarith only [sin_ge_sub_cube ha.le,hh,ha]
  have h₁ : 1 ≤ y*sin a := by
    have ht : √d ≤ y*(sin a*√d) := by
      refine hx.trans ?_
      change y^2 ≤ _
      rw [sq]
      gcongr
      unfold y
      linarith only [mul_le_mul_of_nonneg_right hs (sqrt_nonneg d)]
    rw [← mul_assoc] at ht
    exact le_of_mul_le_mul_right (by simpa using ht) (sqrt_pos.mpr hd)
  have h₂ := pow_le_pow_left₀ zero_le_one h₁ 2
  rw [mul_pow,one_pow] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (bell_pos y).le
  have h₄ := mul_le_mul_of_nonneg_right (short_tail hy)
    (show 0 ≤ y*sin a^2 by positivity)
  change √d * (bell y/(y*(0.79*√d))/sin a^2) ≤ _
  have hsin : 0 < sin a := by linarith only [ha,hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left one_area (by norm_num : (0:ℝ) ≤ 0.00002))
  field_simp
  change y*bell y*(y*sin a^2) ≤ _ at h₄
  linarith only [h₃,h₄,mul_nonneg hp.le (sq_nonneg (sin a))]

lemma second_factor_cost (hd : 400 ≤ d) (ha : 5.3 ≤ √d*a) (hl : L ≤ 1.1*d) :
    12*0.0814*area ≤ secondFactor d a - 15*L/(24*d^2)*area := by
  have hp : 0 < d := by linarith
  have h₁ : 0.251/d ≤ 0.00063 := by rw [div_le_iff₀ hp]; linarith
  have h₂ : 1/d ≤ 0.0025 := by rw [div_le_iff₀ hp]; linarith
  have h₃ : 15*L/(24*d^2) ≤ 0.00172 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_left hd hp.le,hp]
  have h₄ := mul_le_mul (show 0.99937 ≤ 1-0.251/d by linarith)
    (show 0.9975 ≤ 1-1/d by linarith) (by norm_num) (by linarith)
  unfold secondFactor
  rw [add_mul,one_div (√d*a),← div_eq_inv_mul]
  linarith only [short_tail ha,low_bell_tail ha,one_area,
    mul_le_mul_of_nonneg_right h₃ area_pos.le,mul_le_mul_of_nonneg_right h₄ area_pos.le]

end
end Halfspace.Two.Test
