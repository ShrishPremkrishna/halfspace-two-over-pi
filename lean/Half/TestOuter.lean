import Half.TestInner

/-! # Gaussian costs for zero and two deletions

The same argument applies to all coordinates on the first outer arc
and to just the coordinates of weight one on the remaining arc.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {b v : Fin n → ℝ} {x m c : ℝ}

lemma outer_scaled (hb : dot b b = 1) (hv : dot v v = 1)
    (w : Fin n → ℝ) (hm : 0 ≤ m) (hw : ∀ i, w i ≤ m)
    (hs : c + 2*m ≤ ∑ i, w i) (hc : ∀ i, |cos (x*b i)| ≤ exp (-(x^2*w i)/2)) :
    phi (x • b) - integrand (x • b) v ≤ (2+x^2)*exp (-(c*x^2)/2) ∧
    integrand (x • b) v ≤ (2+x^2)*exp (-(c*x^2)/2) := by
  have h (s : Finset (Fin n)) (he : c ≤ ∑ i ∈ s, w i) :
      |∏ i ∈ s, cos ((x • b) i)| ≤ exp (-(c*x^2)/2) := by
    refine (partial_gaussian _ (fun i => x^2*w i) s hc).trans (exp_le_exp.mpr ?_)
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg x)]
  have hp : |phi (x • b)| ≤ exp (-(c*x^2)/2) := h univ (by linarith)
  have he := outer (x • b) v (exp_pos _).le hv hp fun i j hij => h _ (by
    rw [← add_sum_erase _ w (mem_univ i),
      ← add_sum_erase _ w (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)] at hs
    linarith only [hs,hw i,hw j])
  rw [dot_smul_left,dot_smul_right,hb,mul_one,← sq] at he
  constructor
  · linarith only [(le_abs_self _).trans hp,(neg_le_abs _).trans he]
  · linarith only [(le_abs_self _).trans he,exp_pos (-(c*x^2)/2)]

lemma middle_scaled (hb : dot b b = 1) (hv : dot v v = 1)
    (hm : 0 ≤ m) (hw : ∀ i, b i ^ 2 ≤ m) (hx : m*x^2 ≤ 1.77^2) :
    phi (x • b) - integrand (x • b) v ≤ (2+x^2)*exp (-((1-2*m)*x^2)/2) ∧
    integrand (x • b) v ≤ (2+x^2)*exp (-((1-2*m)*x^2)/2) := by
  refine outer_scaled hb hv (fun i => b i ^ 2) hm hw
    (by rw [← dot_self_eq,hb]; linarith) ?_
  intro i
  rw [← mul_pow]
  apply gaussian_cos
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,mul_pow,mul_comm]
  exact (mul_le_mul_of_nonneg_right (hw i) (sq_nonneg x)).trans hx

lemma last_scaled (hb : dot b b = 1) (hv : dot v v = 1)
    (S : Finset (Fin n)) (hm : 0 ≤ m) (hw : ∀ i ∈ S, b i ^ 2 = m)
    (hs : c+2*m ≤ S.card*m) (hx : m*x^2 ≤ 1.77^2) :
    phi (x • b) - integrand (x • b) v ≤ (2+x^2)*exp (-(c*x^2)/2) ∧
    integrand (x • b) v ≤ (2+x^2)*exp (-(c*x^2)/2) := by
  refine outer_scaled hb hv (fun i => if i ∈ S then m else 0) hm
    (fun i => by split <;> simp [hm]) (by simpa [← sum_filter] using hs) ?_
  intro i
  split
  · rw [← hw i ‹_›, ← mul_pow]
    apply gaussian_cos
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs,mul_pow,hw i ‹_›,mul_comm]
    exact hx
  · simpa using abs_cos_le_one (x*b i)

end
end Halfspace.Two.Test
