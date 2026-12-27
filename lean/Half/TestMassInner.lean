import Half.TestWindow

/-! # Lower Gaussian comparison for the merged mass -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ}

private lemma quadratic_exp {x : ℝ} (hx : 0 ≤ x) : 1+x+x^2/2 ≤ exp x := by
  have h := le_of_deriv_nonneg (b := x)
    (f := fun y => exp y - (1+y+y^2/2)) (f' := fun y => exp y - (1+y))
    (fun y => by
      convert (hasDerivAt_exp y).sub (((hasDerivAt_id' y).const_add 1).add
        (((hasDerivAt_id' y).pow 2).div_const 2)) using 1
      ring)
    (by norm_num) (fun y _ _ => by linarith only [add_one_le_exp y]) x hx le_rfl
  exact sub_nonneg.mp h

lemma cos_major {x : ℝ} (hx : |x| ≤ 1.57) :
    0 ≤ cos x * exp (x^2/2) ∧ 1 - x^4/6 ≤ cos x * exp (x^2/2) := by
  have h : |x| ≤ π/2 := by linarith [pi_gt_d6]
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp h).1 (abs_le.mp h).2
  refine ⟨mul_nonneg hc (exp_pos _).le,?_⟩
  refine le_trans ?_ (mul_le_mul (cos_lower6 x) (quadratic_exp (by positivity))
    (by positivity) hc)
  let y := x^2/2
  have hy : y ≤ 1.233 := by
    unfold y
    nlinarith [abs_le.mp hx]
  have hp : 0 ≤ 1/3-31*y/90+13*y^2/180-y^3/180 := by
    linarith only [hy,mul_le_mul_of_nonneg_right hy (sq_nonneg y),sq_nonneg (y-1.233)]
  unfold y at hp
  linarith only [mul_nonneg (sq_nonneg (x^2/2)) hp]

private lemma sum_defect (a r : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hr : ∀ i, 0 ≤ r i) (h : ∀ i, 1-r i ≤ a i) (s : Finset (Fin n)) :
    1 - ∑ i ∈ s, r i ≤ ∏ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    rcases le_total 1 (r i) with he|he
    · exact (by linarith only [he,sum_nonneg (s := s) fun j _ => hr j] :
        1 - (r i + ∑ j ∈ s, r j) ≤ 0).trans (mul_nonneg (ha i) (prod_nonneg fun j _ => ha j))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr he) |>.trans
      (mul_le_mul_of_nonneg_right (h i) (prod_nonneg fun j _ => ha j)))
    linarith only [mul_nonneg (hr i) (sum_nonneg (s := s) fun j _ => hr j)]

lemma mass_inner {b : Fin n → ℝ} {x K : ℝ} (hb : dot b b = 1)
    (hk : ∑ i, b i^4 ≤ K) (hx : ∀ i, |x*b i| ≤ 1.57) :
    bell x - K/6 * (x^4 * bell x) ≤ phi (x • b) := by
  have h := sum_defect (fun i => cos (x*b i) * exp ((x*b i)^2/2))
    (fun i => (x*b i)^4/6) (fun i => (cos_major (hx i)).1)
    (fun i => by positivity) (fun i => (cos_major (hx i)).2) univ
  rw [prod_mul_distrib,← exp_sum,← sum_div,← sum_div] at h
  simp only [mul_pow,← mul_sum,← dot_self_eq,hb,mul_one] at h
  have he : 1 - K/6*x^4 ≤ phi (x • b) * exp (x^2/2) := by
    refine le_trans ?_ h
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ x^4 by positivity)]
  have hp := mul_le_mul_of_nonneg_right he (bell_pos x).le
  rw [mul_assoc,show exp (x^2/2)*bell x = 1 by
    rw [bell,← exp_add,show x^2/2 + -x^2/2 = 0 by ring,exp_zero],mul_one] at hp
  linarith only [hp]

end
end Halfspace.Two.Test
