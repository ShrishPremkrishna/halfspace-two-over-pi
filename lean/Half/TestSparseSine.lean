import Half.TestSparseDrift

/-! # A rational upper bound for a product of odd endpoint factors

The inequality (3+t²) sin² t ≤ 3t² holds globally. Tangency and
AM–GM then give a single rational comparison, without clipping.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n j : ℕ} {k : Fin n → ℤ} {S : Finset (Fin n)} {U F : ℝ}

lemma sine_fraction (t : ℝ) : (3+t^2)*sin t^2 ≤ 3*t^2 := by
  rcases le_total 1.5 (t^2) with hh|hh
  · have he := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one t) 2
    rw [sq_abs,one_pow] at he
    linarith only [hh,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3+t^2)]
  have aux (x : ℝ) (hx : 0 ≤ x) (hu : x^2 ≤ 1.5) :
      (3+x^2)*sin x^2 ≤ 3*x^2 := by
    have hs := sin_nonneg_of_nonneg_of_le_pi hx (by nlinarith only [hu,pi_gt_three,hx])
    have he := pow_le_pow_left₀ hs (sin_upper hx) 2
    have h₁ : x^8 ≤ 1.5*x^6 := by
      linarith only [mul_le_mul_of_nonneg_right hu
        (show 0 ≤ x^6 by positivity)]
    have h₂ : x^10 ≤ 1.5*x^8 := by
      linarith only [mul_le_mul_of_nonneg_right hu
        (show 0 ≤ x^8 by positivity)]
    have h₃ : x^12 ≤ 1.5*x^10 := by
      linarith only [mul_le_mul_of_nonneg_right hu
        (show 0 ≤ x^10 by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3+x^2),
      h₁,h₂,h₃,show 0 ≤ x^10 by positivity,show 0 ≤ x^6 by positivity]
  rcases le_total 0 t with ht|ht
  · exact aux t ht hh
  simpa using aux (-t) (by linarith) (by simpa)

lemma sine_tangent (t q u : ℝ) :
    (3*q+u)^2*sin t^2 ≤ 3*u^2+9*q^2*t^2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3+t^2)
  linarith only [mul_le_mul_of_nonneg_left (sine_fraction t) (sq_nonneg (3*q+u)),
    sq_nonneg (u-q*t^2)]

lemma prod_average (S : Finset (Fin n)) (f : Fin n → ℝ) (r : ℝ)
    (hr : 0 < r) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i ∈ S, f i ≤ S.card*r) :
    ∏ i ∈ S, f i ≤ r^S.card := by
  have he (i : Fin n) : f i ≤ r*exp (f i/r-1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hr.le)
    rw [sub_add_cancel,mul_div_cancel₀ _ hr.ne']
  refine (prod_le_prod₀ (s := S) (fun i _ => hf i) (fun i _ => he i)).trans ?_
  rw [prod_mul_distrib,prod_const,← exp_sum,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (sub_nonpos.mpr ((div_le_iff₀ hr).mpr hs)))

def SineCap (j : ℕ) (U F : ℝ) : Prop :=
  0 < U ∧ 0 ≤ F ∧ (3*U)^j ≤ F^2*(3*(j:ℝ)+U)^j

lemma SineCap.bound (h : SineCap j U F) (hs : S.card = j) (f : Fin n → ℝ)
    (hf : ∑ i ∈ S, f i ^ 2 ≤ U) : |∏ i ∈ S, sin (f i)| ≤ F := by
  obtain ⟨hu,hp,he⟩ := h
  have ht := sum_le_sum (s := S) fun i _ => sine_tangent (f i) j U
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hs,← mul_sum] at ht
  have hr : ∑ i ∈ S, sin (f i)^2 ≤ S.card*(3*U/(3*j+U)) := by
    rw [hs,← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 3*(j:ℝ)+U by positivity)
    linarith only [ht,mul_le_mul_of_nonneg_left hf (sq_nonneg (j:ℝ))]
  apply le_of_sq_le_sq _ hp
  rw [sq_abs,← prod_pow]
  refine (prod_average S _ _ (by positivity) (fun _ => sq_nonneg _) hr).trans ?_
  rw [hs,div_pow,div_le_iff₀ (by positivity)]
  exact he

lemma odd_cos (m : ℤ) (hm : m%2 = 1) (t : ℝ) :
    |cos (π/2*m-t)| = |sin t| := by
  let j := m/2
  have hj : (m:ℝ) = 2*j+1 := by exact_mod_cast (show m = 2*j+1 by unfold j; omega)
  rw [hj,show π/2*(2*(j:ℝ)+1)-t = π/2-t+j*π by ring,cos_add_int_mul_pi,
    cos_pi_div_two_sub,abs_mul,abs_zpow]
  norm_num

lemma SineCap.odd (h : SineCap j U F) (hs : S.card = j)
    (ho : ∀ i ∈ S, k i % 2 = 1) (f : Fin n → ℝ)
    (hf : ∑ i ∈ S, f i ^ 2 ≤ U) :
    |∏ i ∈ S, cos (π/2*vec k i-f i)| ≤ F := by
  have he := h.bound hs f hf
  rw [abs_prod] at he ⊢
  exact (prod_congr rfl fun i hi => odd_cos (k i) (ho i hi) (f i)).le.trans he

end
end Halfspace.Two.Test
