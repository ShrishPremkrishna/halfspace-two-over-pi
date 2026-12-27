import Half.TestFrequency

/-! # The cotangent and cosecant kernels at even levels

The two recurrences are applied away from zero. Thus even the first
step, whose integrand has a removable singularity, needs no limit.
-/
namespace Halfspace.Two.Test
open Real intervalIntegral
open MeasureTheory (volume)
noncomputable section

structure HalfIntegral (f : ℝ → ℝ) (a : ℝ) : Prop where
  integrable : IntervalIntegrable f volume 0 (π/2)
  value : (∫ t in (0:ℝ)..π/2, f t) = π/2*a

namespace HalfIntegral
variable {f g : ℝ → ℝ} {a b : ℝ}

lemma add (hf : HalfIntegral f a) (hg : HalfIntegral g b) :
    HalfIntegral (fun x => f x + g x) (a+b) := by
  refine ⟨hf.integrable.add hg.integrable,?_⟩
  rw [integral_add hf.integrable hg.integrable,hf.value,hg.value,mul_add]

lemma scale (hf : HalfIntegral f a) (r : ℝ) :
    HalfIntegral (fun x => r * f x) (r*a) := by
  refine ⟨hf.integrable.const_mul r,?_⟩
  rw [integral_const_mul,hf.value]; ring

lemma replace (hf : HalfIntegral f a) (he : ∀ t, 0 < t → t < π/2 → f t = g t)
    (ha : a = b) : HalfIntegral g b := by
  have hu : Set.EqOn f g (Set.uIoo 0 (π/2)) := by
    rw [Set.uIoo_of_le (by positivity)]
    exact fun t h => he t h.1 h.2
  refine ⟨hf.integrable.congr_uIoo hu,?_⟩
  rw [← integral_congr_uIoo hu,hf.value,ha]

lemma zero : HalfIntegral (fun _ => 0) 0 := ⟨by simp, by simp⟩

lemma cosine (n : ℕ) : HalfIntegral (fun t => cos (t*(2*n))) (if n = 0 then 1 else 0) := by
  refine ⟨(by fun_prop : Continuous fun t : ℝ => cos (t*(2*n))).intervalIntegrable _ _,?_⟩
  by_cases hn : n = 0
  · simp [hn,integral_const]
  have hd (t : ℝ) : HasDerivAt (fun u => sin (u*(2*n))/(2*n)) (cos (t*(2*n))) t := by
    convert (((hasDerivAt_id' t).mul_const (2*(n:ℝ))).sin.div_const (2*n)) using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => cos (t*(2*n))).intervalIntegrable _ _)]
  simp [hn,show π/2*(2*n) = n*π by ring,sin_nat_mul_pi]

end HalfIntegral

def signKernel (a t : ℝ) := sin (t*a)*cos t / sin t
def absKernel (a t : ℝ) := (1-cos (t*a))/sin t^2

lemma sign_step (a t : ℝ) (ht : sin t ≠ 0) :
    signKernel a t + cos (t*a) + cos (t*(a+2)) = signKernel (a+2) t := by
  unfold signKernel
  rw [show t*(a+2) = t*a+2*t by ring,cos_add,sin_add,sin_two_mul,cos_two_mul]
  field_simp
  linear_combination -2*sin (t*a)*cos t * sin_sq_add_cos_sq t

lemma abs_step (a t : ℝ) (ht : sin t ≠ 0) :
    absKernel a t + 2 * (signKernel a t + cos (t*a)) = absKernel (a+2) t := by
  unfold absKernel signKernel
  rw [show t*(a+2) = t*a+2*t by ring,cos_add,sin_two_mul,cos_two_mul']
  field_simp
  linear_combination cos (t*a) * sin_sq_add_cos_sq t

lemma kernel_nat (n : ℕ) :
    HalfIntegral (signKernel (2*n)) (if n = 0 then 0 else 1) ∧
    HalfIntegral (absKernel (2*n)) (2*n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,ite_true]
    exact ⟨HalfIntegral.zero.replace (by intros; simp [signKernel]) rfl,
      HalfIntegral.zero.replace (by intros; simp [absKernel]) rfl⟩
  | succ n ih =>
    have h := ih.1.add (HalfIntegral.cosine n)
    have ht {t : ℝ} (h₀ : 0 < t) (h₁ : t < π/2) : sin t ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])).ne'
    constructor
    · refine (h.add (HalfIntegral.cosine (n+1))).replace (fun t h₀ h₁ => ?_) ?_
      · rw [Nat.cast_add,Nat.cast_one,mul_add _ (n:ℝ),mul_one]
        exact sign_step _ _ (ht h₀ h₁)
      simp; split <;> norm_num
    refine (ih.2.add (h.scale 2)).replace (fun t h₀ h₁ => ?_) ?_
    · rw [Nat.cast_add,Nat.cast_one,mul_add _ (n:ℝ),mul_one]
      exact abs_step _ _ (ht h₀ h₁)
    push_cast
    split <;> ring

lemma kernel_even {a : ℝ} (h : ∃ j : ℤ, a = 2*(j:ℝ)) :
    HalfIntegral (signKernel a) (Real.sign a) ∧ HalfIntegral (absKernel a) |a| := by
  obtain ⟨j,rfl⟩ := h
  have he (n : ℕ) : HalfIntegral (signKernel (2*n)) (Real.sign (2*n)) ∧
      HalfIntegral (absKernel (2*n)) |2*(n:ℝ)| := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ))]
    by_cases hn : n = 0
    · simpa [hn] using kernel_nat n
    rw [Real.sign_of_pos (by positivity : 0 < 2*(n:ℝ))]
    simpa [hn] using kernel_nat n
  cases j with
  | ofNat n => simpa using he n
  | negSucc n =>
    rw [Int.cast_negSucc,mul_neg,abs_neg,Real.sign_neg]
    obtain ⟨hs,ha⟩ := he (n+1)
    exact ⟨(hs.scale (-1)).replace (by intros; simp [signKernel,neg_div]) (by ring),
      ha.replace (by intros; simp [absKernel]) rfl⟩

end
end Halfspace.Two.Test
