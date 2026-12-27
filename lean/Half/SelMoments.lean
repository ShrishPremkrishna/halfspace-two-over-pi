import Half.SelNormal

/-! # Gaussian moments on half-lines with arbitrary lower endpoint -/

namespace Halfspace.Two.Sel
open Real MeasureTheory
noncomputable section

def monomial (τ : ℝ) (k : ℕ) (x : ℝ) := x^k * exp (-τ*x^2)

lemma monomial_int {τ : ℝ} (ht : 0 < τ) (k : ℕ) : Integrable (monomial τ k) := by
  unfold monomial
  simpa only [rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq ht
    (show (-1:ℝ) < (k:ℝ) from by linarith [Nat.cast_nonneg (α := ℝ) k])

def momentDeriv (τ : ℝ) (k : ℕ) (x : ℝ) :=
  k * monomial τ (k-1) x - 2*τ * monomial τ (k+1) x

lemma monomial_deriv (τ : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (monomial τ k) (momentDeriv τ k x) x := by
  refine ((hasDerivAt_pow k x).mul (((hasDerivAt_pow 2 x).const_mul (-τ)).exp)).congr_deriv ?_
  simp [momentDeriv, monomial, pow_succ]
  ring

lemma momentDeriv_int {τ : ℝ} (ht : 0 < τ) (k : ℕ) : Integrable (momentDeriv τ k) :=
  ((monomial_int ht _).const_mul (k:ℝ)).sub ((monomial_int ht _).const_mul (2*τ))

lemma moment_recurrence {τ : ℝ} (ht : 0 < τ) (k : ℕ) (R : ℝ) :
    (∫ x in Set.Ioi R, monomial τ (k+1) x) =
      (k * (∫ x in Set.Ioi R, monomial τ (k-1) x) + monomial τ k R) / (2*τ) := by
  have hi : IntegrableOn (momentDeriv τ k) (Set.Ioi R) := (momentDeriv_int ht k).integrableOn
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun x _ => monomial_deriv τ k x) hi (monomial_int ht k).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => monomial_deriv τ k x) hi hlim
  unfold momentDeriv at h
  rw [integral_sub ((monomial_int ht _).const_mul _).integrableOn
    ((monomial_int ht _).const_mul _).integrableOn, integral_const_mul, integral_const_mul] at h
  rw [eq_div_iff (by positivity)]
  linarith

lemma moment_full {τ : ℝ} (ht : 0 < τ) (k : ℕ) :
    (∫ x, monomial τ (k+1) x) = k * (∫ x, monomial τ (k-1) x) / (2*τ) := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (monomial_deriv τ k)
    (momentDeriv_int ht k) (monomial_int ht k)
  unfold momentDeriv at h
  rw [integral_sub ((monomial_int ht _).const_mul _) ((monomial_int ht _).const_mul _),
    integral_const_mul, integral_const_mul] at h
  rw [eq_div_iff (by positivity)]
  linarith

lemma moment_zero (τ : ℝ) : (∫ x, monomial τ 0 x) = √(π/τ) := by
  simpa [monomial] using integral_gaussian τ

lemma moment_one {τ : ℝ} (ht : 0 < τ) : (∫ x, monomial τ 1 x) = 0 := by
  simpa using moment_full ht 0

lemma moment_two {τ : ℝ} (ht : 0 < τ) :
    (∫ x, monomial τ 2 x) = √(π/τ)/(2*τ) := by
  simpa [moment_zero] using moment_full ht 1

lemma moment_tail {τ : ℝ} (ht : 0 < τ) (R : ℝ) :
    (∫ x in Set.Ioi R, monomial τ 1 x) = exp (-τ*R^2)/(2*τ) := by
  simpa [monomial] using moment_recurrence ht 0 R

end
end Halfspace.Two.Sel
