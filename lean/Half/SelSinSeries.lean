import Half.SelRound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Sine on the reduced half-turn

At |x| ≤ 2 each successive absolute term contracts by at least a
factor 2/3. Keep the coefficient of the last term variable to account
for each rounded step of the checker. -/

namespace Halfspace.Two.Sel.Middle
open Real Finset Nat
noncomputable section

def sineTerm (x : ℝ) (k : ℕ) := (-1)^k*x^(2*k+1)/(2*k+1)!

lemma sine_step (x : ℝ) (k : ℕ) :
    sineTerm x (k+1) = -sineTerm x k * (x^2/((2*k+2:ℝ)*(2*k+3))) := by
  unfold sineTerm
  rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,factorial_succ,factorial_succ]
  push_cast
  have h := factorial_pos (2*k+1)
  field_simp
  ring

lemma term_decrease {x : ℝ} (hx : |x| ≤ 2) : Antitone fun k => |sineTerm x k| := by
  apply antitone_nat_of_succ_le
  intro k
  rw [sine_step,abs_mul,abs_neg]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_of_nonneg (by positivity : 0 ≤ x^2/((2*k+2:ℝ)*(2*k+3))),
    div_le_one (by positivity)]
  nlinarith [sq_abs x,abs_nonneg x,show 0 ≤ (k:ℝ) by positivity]

lemma term_bound {x : ℝ} (hx : |x| ≤ 2) (k : ℕ) : |sineTerm x k| ≤ 2 := by
  refine (term_decrease hx (Nat.zero_le k)).trans ?_
  simpa [sineTerm] using hx

lemma sine_tail {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2) :
    |sin x - ∑ i ∈ range 14, sineTerm x i| ≤ 1/(D:ℝ) := by
  have hm : Antitone fun m : ℕ => x^(2*m+1)/(2*m+1)! := by
    simpa [sineTerm,abs_div,abs_of_nonneg hx] using
      term_decrease (show |x| ≤ 2 by rwa [abs_of_nonneg hx])
  have hs : Summable fun m : ℕ => x^(2*m+1)/(2*m+1)! := by
    simpa [abs_div,abs_of_nonneg hx] using (Real.hasSum_sin x).summable.abs
  have he : |sin x - ∑ i ∈ range 14, sineTerm x i| ≤ x^29/(29:ℕ)! := by
    simpa [Real.sin_eq_tsum,sineTerm,mul_div_assoc] using
      alternating_series_error_bound _ hm hs 14
  refine he.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hu 29) (by positivity)).trans ?_)
  norm_num [D,Nat.factorial]

end
end Halfspace.Two.Sel.Middle
