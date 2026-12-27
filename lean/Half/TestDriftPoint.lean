import Half.TestSingle

/-! # Cubic approximation to the drift on the central interval -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {t c : ℝ}

def sinError (u : ℝ) := sin u - (u+u^3/3)*cos u

lemma sin_error {u : ℝ} (h : |u| ≤ 1.77) : |sinError u| ≤ 2/15*|u|^5 := by
  have he : |sinError u| = |sinError (|u|)| := by
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu]
    rw [abs_of_nonpos hu,show sinError (-u) = -sinError u by
      unfold sinError; rw [sin_neg,cos_neg]; ring,abs_neg]
  rw [he]
  generalize hx : |u| = x at *
  have hp : 0 ≤ x := hx ▸ abs_nonneg u
  have hn : 0 ≤ sinError x := by
    unfold sinError
    rw [sub_nonneg,mul_comm]
    rcases le_total x (π/2) with hl|hl
    · exact tan_quartic hp hl
    exact (mul_nonpos_of_nonpos_of_nonneg
      (cos_nonpos_of_pi_div_two_le_of_le hl (by linarith [pi_gt_three])) (by positivity)).trans
      (sin_nonneg_of_nonneg_of_le_pi hp (by linarith [pi_gt_three]))
  rw [abs_of_nonneg hn,sinError]
  have hm : x^2 ≤ 27 := by nlinarith
  linarith only [sin_upper hp,mul_le_mul_of_nonneg_left (cos_lower6 x)
    (show 0 ≤ x+x^3/3 by positivity),mul_le_mul_of_nonneg_right hm (pow_nonneg hp 7)]

def cubicResidual (k : Fin n → ℤ) (c : ℝ) (i : Fin n) :=
  vec k i ^ 3 - c * vec k i

def driftError (k : Fin n → ℤ) (t : ℝ) (i : Fin n) :=
  sinError (t*vec k i) * singleCos (t • vec k) i

lemma drift_split (ho : dot (vec k) v = 0) (t c : ℝ) :
    driftProduct k v t =
      t^3/3 * dot v (cubicResidual k c) * phi (t • vec k) +
        ∑ i, v i * driftError k t i := by
  have he := congrArg (fun x => (t+t^3/3*c) * x * phi (t • vec k)) ho
  simp only [mul_zero,zero_mul] at he
  rw [drift_sum,← add_zero (∑ i, v i * driftError k t i),← he]
  simp only [dot,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [single_split _ i]
  simp only [driftError,sinError,cubicResidual,Pi.smul_apply,smul_eq_mul]
  ring

lemma single_short (hb : ∀ i, |t*vec k i| ≤ 1.77)
    (hc : ∀ i, c^2 ≤ mass k-vec k i ^ 2) (i : Fin n) :
    |singleCos (t • vec k) i| ≤ bell (c*t) := by
  refine (single_bound (r := fun j => (t*vec k j)^2) i
    (fun j => gaussian_cos (hb j))).trans ?_
  simp only [mul_pow,← mul_sum,← dot_self_eq,bell,exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (hc i) (sq_nonneg t)
  unfold mass at h
  linarith only [h]

lemma drift_error_bound (hv : dot v v = 1) (ht : 0 ≤ t) (hb : ∀ i, |t*vec k i| ≤ 1.77)
    (hc : ∀ i, c^2 ≤ mass k-vec k i ^ 2) :
    |∑ i, v i * driftError k t i| ≤
      2/15*t^5 * bell (c*t) * √(∑ i, vec k i ^ 10) := by
  have he : (∑ i, vec k i ^ 10) = ∑ i, (vec k i ^ 5)^2 := by simp only [← pow_mul]
  rw [he]
  refine cs_major (w := fun i => vec k i ^ 5) hv (by have := bell_pos (c*t); positivity) ?_
  intro i
  rw [driftError,abs_mul]
  refine (mul_le_mul (sin_error (hb i)) (single_short hb hc i) (abs_nonneg _)
    (by positivity)).trans ?_
  rw [abs_mul,abs_of_nonneg ht,abs_pow]
  exact le_of_eq (by ring)

lemma drift_point (hd : 0 < mass k) (ho : dot (vec k) v = 0) (hv : dot v v = 1)
    (ht : 0 ≤ t) (hu : t ≤ π/2) (hb : ∀ i, |t*vec k i| ≤ 1.77)
    (hc : ∀ i, c^2 ≤ mass k-vec k i ^ 2) (r : ℝ) :
    |driftIntegrand k v t| ≤
      √(dot (cubicResidual k r) (cubicResidual k r))/3 * (t^2*bell (√(mass k)*t)) +
      2/15*√(∑ i, vec k i ^ 10) * (t^4*bell (c*t)) := by
  rcases ht.eq_or_lt with ht|ht
  · subst t; simp [driftIntegrand]
  have hsin := sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hu
  have hcot : t*cos t ≤ sin t := by
    linarith only [tan_quartic ht.le hu,mul_nonneg hcos (pow_nonneg ht.le 3)]
  have hp : |phi (t • vec k)| ≤ bell (√(mass k)*t) := by
    refine (partial_gaussian (t • vec k) (fun i => (t*vec k i)^2) univ
      (fun i => gaussian_cos (hb i))).trans_eq ?_
    simp only [mul_pow,← mul_sum,← dot_self_eq,bell,sq_sqrt hd.le]
    unfold mass
    congr 1; ring
  have hm : |dot v (cubicResidual k r)| ≤ √(dot (cubicResidual k r) (cubicResidual k r)) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_abs,sq_sqrt (dot_self_nonneg _)]
    simpa only [hv,one_mul] using dot_cs v (cubicResidual k r)
  rw [driftIntegrand,abs_div,abs_mul,abs_of_nonneg hcos,abs_of_pos hsin]
  apply le_trans (b := |driftProduct k v t| / t)
  · rw [div_le_div_iff₀ hsin ht]
    linarith only [mul_le_mul_of_nonneg_left hcot (abs_nonneg (driftProduct k v t))]
  rw [div_le_iff₀ ht,drift_split ho t r]
  refine (abs_add_le _ _).trans ((add_le_add (b := t^3/3 * √(dot (cubicResidual k r) (cubicResidual k r)) * bell (√(mass k)*t)) ?_ (drift_error_bound hv ht.le hb hc)).trans ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < t^3/3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hp (abs_nonneg _) (by positivity)
  exact le_of_eq (by ring)

end
end Halfspace.Two.Test
