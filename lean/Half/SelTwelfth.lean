import Half.SelCentral

/-! # The origin estimate with terms through degree twelve

For the truncated tangent p use the sign of 1 + p² - p'. An integrating
factor makes this a comparison on the closed interval, even at π/2. -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section

def logPoly (x : ℝ) := x^2/2 + x^4/12 + x^6/45 + x^8*17/2520 +
  x^10*31/14175 + x^12*691/935550

def tanPoly (x : ℝ) := x + x^3/3 + x^5*2/15 + x^7*17/315 +
  x^9*62/2835 + x^11*1382/155925

def tanSlope (x : ℝ) := 1 + x^2 + x^4*2/3 + x^6*17/45 + x^8*62/315 +
  x^10*1382/14175

lemma logPoly_deriv (x : ℝ) : HasDerivAt logPoly (tanPoly x) x := by
  refine ((((((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_pow 4 x).div_const 12)).add
    ((hasDerivAt_pow 6 x).div_const 45)).add (((hasDerivAt_pow 8 x).mul_const 17).div_const 2520)).add
    (((hasDerivAt_pow 10 x).mul_const 31).div_const 14175) |>.add
    (((hasDerivAt_pow 12 x).mul_const 691).div_const 935550)).congr_deriv ?_
  unfold tanPoly
  norm_num
  ring

lemma tanPoly_deriv (x : ℝ) : HasDerivAt tanPoly (tanSlope x) x := by
  refine (((((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3)).add
    (((hasDerivAt_pow 5 x).mul_const 2).div_const 15)).add
    (((hasDerivAt_pow 7 x).mul_const 17).div_const 315)).add
    (((hasDerivAt_pow 9 x).mul_const 62).div_const 2835) |>.add
    (((hasDerivAt_pow 11 x).mul_const 1382).div_const 155925)).congr_deriv ?_
  unfold tanSlope
  norm_num
  ring

lemma riccati (x : ℝ) : 0 ≤ 1 + tanPoly x ^ 2 - tanSlope x := by
  unfold tanPoly tanSlope
  ring_nf
  positivity

lemma tan_twelfth {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π/2) :
    0 ≤ sin x - tanPoly x * cos x := by
  have h := le_of_deriv_nonneg
    (f := fun t => (sin t - tanPoly t * cos t) * exp (-logPoly t))
    (f' := fun t => (1 + tanPoly t ^ 2 - tanSlope t) * cos t * exp (-logPoly t))
    (b := π/2) (fun t => by
      refine (((hasDerivAt_sin t).sub ((tanPoly_deriv t).mul (hasDerivAt_cos t))).mul
        (logPoly_deriv t).neg.exp).congr_deriv ?_
      simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
      ring) (by simp [tanPoly]) (fun t ht ht' =>
        mul_nonneg (mul_nonneg (riccati t)
          (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) ht')) (exp_pos _).le)
    x hx hu
  exact nonneg_of_mul_nonneg_left h (exp_pos _)

lemma cos_twelfth {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π/2) :
    cos x ≤ exp (-logPoly x) := by
  have h := le_of_deriv_nonneg
    (f := fun t => 1 - cos t * exp (logPoly t))
    (f' := fun t => (sin t - tanPoly t * cos t) * exp (logPoly t))
    (b := π/2) (fun t => by
      refine (((hasDerivAt_cos t).mul (logPoly_deriv t).exp).const_sub 1).congr_deriv ?_
      ring) (by simp [logPoly]) (fun _ ht ht' => mul_nonneg (tan_twelfth ht ht') (exp_pos _).le)
    x hx hu
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact sub_nonneg.mp h

variable {n : ℕ} {a : Fin n → ℝ}

def higher (y m₆ m₈ m₁₀ m₁₂ : ℝ) :=
  y^3*m₆/45 + y^4*m₈*17/2520 + y^5*m₁₀*31/14175 + y^6*m₁₂*691/935550

theorem central_twelfth {y b m₆ m₈ m₁₀ m₁₂ : ℝ}
    (ha : dot a a = 1) (hb : beta a = b^2)
    (h₆ : m₆ ≤ ∑ i, a i ^ 6) (h₈ : m₈ ≤ ∑ i, a i ^ 8)
    (h₁₀ : m₁₀ ≤ ∑ i, a i ^ 10) (h₁₂ : m₁₂ ≤ ∑ i, a i ^ 12)
    (hc : ∀ i, 0 ≤ y*a i ∧ y*a i ≤ π/2) :
    (∏ i, cos (y*a i)) ≤ exp (-(y^2/2 + (y^2)^2*b^2/12 +
      higher (y^2) m₆ m₈ m₁₀ m₁₂)) := by
  refine (prod_le_prod₀ (f := fun i => cos (y*a i)) (s := univ)
    (fun i _ => cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [pi_pos,(hc i).1]) (hc i).2)
    (fun i _ => cos_twelfth (hc i).1 (hc i).2)).trans ?_
  rw [← exp_sum, exp_le_exp, sum_neg_distrib, neg_le_neg_iff]
  rw [dot_self_eq] at ha
  unfold beta at hb
  simp only [logPoly, mul_pow, sum_add_distrib, ← sum_div, ← sum_mul, ← mul_sum,
    ha, hb, mul_one, higher, ← pow_mul]
  norm_num
  simp only [← add_assoc]
  gcongr

end
end Halfspace.Two.Sel.Middle
