import Half.SelCells

/-! # The sixth-order central estimate for selection (Select §10.1) -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ}

/-- Bound the derivative of the log cosine without dividing by the cosine. -/
lemma tan_sixth {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π / 2) :
    cos x * (x + x ^ 3 / 3 + 2 * x ^ 5 / 15) ≤ sin x := by
  have p := le_of_deriv_nonneg
    (f := fun y => sin y - cos y * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15))
    (f' := fun y => sin y * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15) -
      cos y * (y ^ 2 + 2 * y ^ 4 / 3)) (b := π / 2)
    (fun y => by
      have h := (hasDerivAt_sin y).sub ((hasDerivAt_cos y).mul
        (((hasDerivAt_id y).add ((hasDerivAt_pow 3 y).div_const 3)).add
        (((hasDerivAt_pow 5 y).const_mul 2).div_const 15)))
      refine h.congr_deriv ?_
      simp
      ring) (by simp) (fun y hy hy' => by
        have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(π/2) ≤ y) hy'
        have hs := sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
        have h := mul_le_mul_of_nonneg_right (tan_quartic hy hy')
          (by positivity : 0 ≤ y + y^3/3)
        linarith only [h, show 0 ≤ cos y * y^6 by positivity,
          show 0 ≤ sin y * y^5 by positivity]) x hx hu
  exact sub_nonneg.mp p

lemma cos_sixth {x : ℝ} (h : |x| ≤ π / 2) :
    cos x ≤ exp (-(x ^ 2 / 2 + x ^ 4 / 12 + x ^ 6 / 45)) := by
  have p := le_of_deriv_nonneg
    (f := fun y => 1 - cos y * exp (y ^ 2 / 2 + y ^ 4 / 12 + y ^ 6 / 45))
    (f' := fun y => (sin y - cos y * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15)) *
      exp (y ^ 2 / 2 + y ^ 4 / 12 + y ^ 6 / 45)) (b := π / 2)
    (fun y => by
      have hd := ((hasDerivAt_cos y).mul
        ((((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 12)).add
        ((hasDerivAt_pow 6 y).div_const 45)).exp).const_sub 1
      refine hd.congr_deriv ?_
      simp
      ring) (by simp) (fun _ l u => mul_nonneg (sub_nonneg.mpr (tan_sixth l u))
        (exp_pos _).le) |x| (abs_nonneg _) h
  rw [cos_abs, sq_abs, show |x| ^ 4 = x ^ 4 from Even.pow_abs (by decide) x,
      show |x| ^ 6 = x ^ 6 from Even.pow_abs (by decide) x] at p
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact sub_nonneg.mp p

def beta (a : Fin n → ℝ) := ∑ i, a i ^ 4

lemma beta_sq {a : Fin n → ℝ} (ha : dot a a = 1) : beta a ^ 2 ≤ ∑ i, a i ^ 6 := by
  have h := dot_cs a (fun i => a i ^ 3)
  rw [ha, one_mul, dot_self_eq, dot] at h
  simpa only [beta, ← pow_mul, show 3 * 2 = (6:ℕ) by rfl, ← pow_succ'] using h

/-- Pointwise central gain. Both endpoints of the origin cell are included. -/
theorem central {a : Fin n → ℝ} (ha : dot a a = 1) {z : ℝ}
    (hz : ∀ i, |π * z * a i| ≤ π / 2) :
    product a z ≤ exp (-((π*z)^2 / 2 + (π*z)^4 * beta a / 12 +
      (π*z)^6 * beta a ^ 2 / 45)) := by
  have h : product a z ≤ ∏ i, exp (-((π*z*a i)^2/2 + (π*z*a i)^4/12 +
      (π*z*a i)^6/45)) := by
    refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => cos_sixth (hz i))
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp (hz i)).1 (abs_le.mp (hz i)).2
  refine h.trans ?_
  rw [← exp_sum, exp_le_exp, sum_neg_distrib, neg_le_neg_iff]
  simp only [mul_pow (π*z), sum_add_distrib, ← sum_div, ← mul_sum, ← dot_self_eq a, ha,
    mul_one, beta]
  gcongr
  exact beta_sq ha

end
end Halfspace.Two.Sel
