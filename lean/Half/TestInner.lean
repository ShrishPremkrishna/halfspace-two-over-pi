import Half.TestTan

/-! # Inner covariance bounds in normalized frequency -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {b v : Fin n → ℝ}

lemma partial_gaussian (b w : Fin n → ℝ) (s : Finset (Fin n))
    (hw : ∀ i, |cos (b i)| ≤ exp (-(w i)/2)) :
    |∏ i ∈ s, cos (b i)| ≤ exp (-(∑ i ∈ s, w i)/2) := by
  rw [abs_prod, ← sum_neg_distrib, sum_div, exp_sum]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hw i

lemma inner_error {M A : ℝ} (hv : dot v v = 1) (hp : dot b v = 0)
    (hm : ∀ i, b i ^ 2 ≤ M) (hM : M ≤ 1.10^2) (hm' : 0 ≤ M)
    (ha : ∑ i, b i ^ 4 ≤ A) :
    phi b - exp (-(dot b b)/2) * (7/15*M*A) ≤ integrand b v ∧
    integrand b v ≤ exp (-(dot b b)/2) * (1+M+5.5/3*M^2) := by
  have hh (i : Fin n) : |b i| ≤ 1.10 := le_of_sq_le_sq
    (by rw [sq_abs]; exact (hm i).trans hM) (by norm_num)
  have hc (i : Fin n) : 0 < cos (b i) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hh i)
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have h₀ : 0 ≤ phi b := prod_nonneg fun i _ => (hc i).le
  have hφ : phi b ≤ exp (-(dot b b)/2) := by
    rw [dot_self_eq]
    exact (le_abs_self _).trans (partial_gaussian b (fun i => b i ^ 2) univ
      fun i => gaussian_cos ((hh i).trans (by norm_num)))
  have hj : (∑ i, (v i * tan (b i))^2) ≤ M+5.5/3*M^2 := by
    calc
      _ ≤ ∑ i, v i ^ 2 * (M+5.5/3*M^2) := by
        apply sum_le_sum
        intro i _
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ((tan_bounds (hh i)).1.trans ?_) (sq_nonneg _)
        linarith only [hm i, pow_le_pow_left₀ (sq_nonneg _) (hm i) 2]
      _ = _ := by rw [← sum_mul, ← dot_self_eq, hv, one_mul]
  have ht : dot v (tanVec b) ^ 2 ≤ 7/15*M*A := by
    have h := dot_cs v (tanVec b - b)
    rw [dot_sub_right, dot_comm v b, hp, sub_zero, hv, one_mul,dot_self_eq] at h
    refine h.trans ?_
    calc
      _ ≤ ∑ i, 7/15*M*b i^4 := by
        apply sum_le_sum
        intro i _
        refine (tan_bounds (hh i)).2.trans ?_
        linarith only [mul_le_mul_of_nonneg_right (hm i) (show 0 ≤ b i^4 by positivity)]
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ha (by positivity)
  rw [central b v (fun i => (hc i).ne'), hv]
  constructor
  · have h₁ := mul_le_mul hφ ht (sq_nonneg _) (exp_pos _).le
    have h₂ := sum_nonneg (s := univ) fun i _ => sq_nonneg (v i * tan (b i))
    linarith only [h₁,mul_nonneg h₀ h₂]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ 1+M+5.5/3*M^2))
    exact mul_le_mul_of_nonneg_left (by linarith only [hj,sq_nonneg (dot v (tanVec b))]) h₀

lemma inner_scaled {s R x : ℝ} (hb : dot b b = 1) (hv : dot v v = 1) (hp : dot b v = 0)
    (hs : 0 ≤ s) (hm : ∀ i, b i^2 ≤ s) (hM : s*x^2 ≤ 1.10^2)
    (ha : ∑ i, b i ^ 4 ≤ R) :
    phi (x • b) - exp (-x^2/2) * (7/15*s*R*x^6) ≤ integrand (x • b) v ∧
    integrand (x • b) v ≤ exp (-x^2/2) * (1+s*x^2+5.5/3*s^2*x^4) := by
  have h₁ : ∀ i, ((x • b) i)^2 ≤ s*x^2 := by
    intro i
    rw [Pi.smul_apply,smul_eq_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)
  have h₂ : ∑ i, ((x • b) i)^4 ≤ x^4*R := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have h := inner_error hv (by rw [dot_smul_left,hp,mul_zero] : dot (x • b) v = 0)
    h₁ hM (by positivity) h₂
  rw [dot_smul_left,dot_smul_right,hb,mul_one,← sq] at h
  convert h using 2 <;> ring

end
end Halfspace.Two.Test
