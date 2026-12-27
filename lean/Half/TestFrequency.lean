import Half.TestLightTest

/-! # Fourier inversion for the tie law

Use the period π when the total weight is even. Integrating against
a character of a nonzero level gives zero, including negative levels.
-/
namespace Halfspace.Two.Test
open Real Finset MeasureTheory
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ}

def EvenForm (k : Fin n → ℤ) : Prop :=
  ∀ x, ∃ j : ℤ, lin (vec k) x = 2 * (j : ℝ)

lemma even_block {w : Fin n → ℕ} {t : ℕ} (ht : ∑ i, w i = 2*t) :
    EvenForm (block w) := by
  intro x
  refine ⟨(level w x : ℤ) - t, ?_⟩
  rw [block_lin ht]
  push_cast
  rfl

private lemma integral_level (a b : ℝ) (he : ∃ j : ℤ, a = 2 * (j : ℝ)) :
    (∫ t in -(π/2)..π/2, cos (t*a+b)) = π * (if a = 0 then cos b else 0) := by
  by_cases ha : a = 0
  · simp [ha, intervalIntegral.integral_const]
  rw [ite_eq_right ha, mul_zero]
  have hd (t : ℝ) :
      HasDerivAt (fun x => sin (x*a+b)/a) (cos (t*a+b)) t := by
    convert (((hasDerivAt_id' t).mul_const a |>.add_const b).sin.div_const a) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by exact (by fun_prop : Continuous fun t : ℝ => cos (t*a+b)).intervalIntegrable _ _)]
  obtain ⟨j,hj⟩ := he
  rw [show π/2*a+b = -(π/2)*a+b+j*(2*π) by rw [hj]; ring,
    sin_add_int_mul_two_pi, sub_self]

lemma integral_ties (he : EvenForm k) (f b : Cube n → ℝ) :
    (∫ t in -(π/2)..π/2, Ex (fun x => f x * cos (t*lin (vec k) x+b x))) =
      π * ties k (fun x => f x * cos (b x)) := by
  unfold Ex ties
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum,
    Ex, ← mul_div_assoc, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro x _
    rw [intervalIntegral.integral_const_mul, integral_level _ _ (he x)]
    split <;> ring
  · intro x _
    exact (by fun_prop : Continuous fun t : ℝ => f x * cos (t*lin (vec k) x + b x)).intervalIntegrable _ _

def product (k : Fin n → ℤ) (v : Fin n → ℝ) (s t : ℝ) :=
  ∏ i, cos (t * vec k i + s * v i)

theorem shifted_eq (he : EvenForm k) (v : Fin n → ℝ) (s : ℝ) :
    shifted k v s = normFactor k / π * ∫ t in -(π/2)..π/2, product k v s t := by
  have hp (t : ℝ) : product k v s t = Ex (fun x => 1 * cos (t*lin (vec k) x+s*lin v x)) := by
    simpa [product, lin_add, lin_smul] using (Ex_cos (t • vec k + s • v) 0).symm
  simp only [hp]
  rw [integral_ties he (fun _ => 1) (fun x => s * lin v x)]
  simp only [one_mul, shifted, tied]
  field_simp

end
end Halfspace.Two.Test
