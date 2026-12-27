import Half.TestOuter

/-! # Integrating the inner arc

Finite Gaussian moments are bounded by integration by parts. Only the
zeroth moment uses the improper Gaussian integral. -/
namespace Halfspace.Two.Test
open Real MeasureTheory
noncomputable section

def bell (x : ℝ) := exp (-x^2/2)
def area := √(π/2)

@[fun_prop] lemma bell_cont : Continuous bell := by unfold bell; fun_prop

lemma bell_pos (x : ℝ) : 0 < bell x := exp_pos _

lemma bell_deriv (x : ℝ) : HasDerivAt bell (-(x*bell x)) x := by
  unfold bell
  convert (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

def truncated (a : ℝ) (j : ℕ) := ∫ x in (0:ℝ)..a, x^j * bell x

lemma truncated_zero {a : ℝ} (ha : 0 ≤ a) : truncated a 0 ≤ area := by
  have he : (fun x : ℝ => x^0 * bell x) = fun x => exp (-(1/2:ℝ)*x^2) := by
    funext x
    simp only [pow_zero,one_mul,bell]
    congr 1; ring
  rw [truncated, he, intervalIntegral.integral_of_le ha]
  have hh := integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))
  refine (setIntegral_mono_set (s := Set.Ioc (0:ℝ) a) (hh.integrableOn (s := Set.Ioi 0))
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    (Filter.Eventually.of_forall fun _ h => h.1)).trans ?_
  rw [integral_gaussian_Ioi,area]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [div_pow, sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

lemma truncated_step {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    truncated a (j+2) ≤ (j+1 : ℝ) * truncated a j := by
  let f := fun x : ℝ => x^(j+1)*bell x
  have hd (x : ℝ) : HasDerivAt f (((j:ℝ)+1)*(x^j*bell x)-x^(j+2)*bell x) x := by
    convert ((hasDerivAt_id' x).pow (j+1)).mul (bell_deriv x) using 1
    simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := a)
    (fun x _ => hd x) (by exact (by fun_prop : Continuous fun x : ℝ =>
      ((j:ℝ)+1)*(x^j*bell x)-x^(j+2)*bell x).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul] at h
  · unfold f at h
    rw [zero_pow (by omega : j+1 ≠ 0),zero_mul,sub_zero] at h
    exact sub_nonneg.mp ((mul_nonneg (pow_nonneg ha _) (bell_pos _).le).trans h.ge)
  · exact (by fun_prop : Continuous fun x : ℝ => ((j:ℝ)+1)*(x^j*bell x)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ => x^(j+2)*bell x).intervalIntegrable _ _

lemma moments {a : ℝ} (ha : 0 ≤ a) :
    truncated a 2 ≤ area ∧ truncated a 4 ≤ 3*area ∧ truncated a 6 ≤ 15*area := by
  have h := truncated_zero ha
  have h₂ := truncated_step ha 0
  have h₄ := truncated_step ha 2
  have h₆ := truncated_step ha 4
  norm_num at h₂ h₄ h₆
  exact ⟨by linarith,by linarith,by linarith⟩

end
end Halfspace.Two.Test
