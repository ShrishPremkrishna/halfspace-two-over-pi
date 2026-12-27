import Half.YcPhase
import Half.FlatTest

/-! # The inverse estimate needs only the absolute first moment -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

theorem inverse_moment (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1)
    {M : ℝ} (h₃ : E (fun x y => |form a b x y|) ≤ M) :
    E (fun x y => let z := |form a b x y| / scale n (dot a a)
                  z*(z-1)^2) ≤
      ((n:ℝ)-1)/n * M^2 - ((n:ℝ)-2)/(2*(n-1)) := by
  let d := scale n (dot a a)
  have hd : 0 < d := scale_pos hn (dot_self_nonneg _)
  have e (t : ℝ) : |t|/d * (|t|/d-1)^2 = |t|^3/d^3 - 2*t^2/d^2 + |t|/d := by
    rw [← sq_abs t]; ring
  have h₁ : scale n (dot a a)^2 = 2*(dot b b+n*dot a a/(n-2)) := by
    have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
    have h₂ : 0 < (n:ℝ)-2 := by linarith
    rw [scale_sq hn (dot_self_nonneg _), show dot b b = 1-dot a a by linarith]
    field_simp; ring
  have h₂ := form_third hn he ha b
  rw [← h₁] at h₂
  have h₄ := inverse_alg hn (dot_self_nonneg a) h₃ h₂
  change E (fun x y => |form a b x y|/d * (|form a b x y|/d-1)^2) ≤ _
  simp only [e, E_add, E_sub, E_div, E_mul_left, form_second he ha]
  rw [show dot b b = 1-dot a a by linarith]
  exact h₄

private lemma large_scalar {t : ℝ} (ht : 12 ≤ t) :
    (t-1)/t * 0.51 - (t-2)/(2*(t-1)) < 0.013 := by
  have h : 0 < t-1 := by linarith
  have h' : 0 < t := by linarith
  field_simp
  nlinarith [sq_nonneg (t-12)]

theorem large_inverse (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1)
    (hw : Deficit a b (√0.51)) :
    E (fun x y => let z := |form a b x y| / scale n (dot a a)
                  z*(z-1)^2) < 0.013 := by
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  refine (inverse_moment (by omega) he ha hv hw.mean.le).trans_lt (lt_of_le_of_lt ?_ (large_scalar hn'))
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 0.51)]

theorem large_phase (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1)
    (hw : Deficit a b (√0.51)) :
    1 - 0.2834 ≤ E (fun x y => cos (2*π / scale n (dot a a) * form a b x y)) := by
  refine le_trans ?_ (phase_mean (by omega) (large_inverse hn he ha hv hw).le)
  norm_num

/-- The size, four linear bounds, inverse moment cutoff and rounding radius. -/
inductive SmallCase : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop
  | six : SmallCase 6 72041 650 1027 433 0.032493 0.2499
  | eight : SmallCase 8 71736 679 981 300 0.021709 0.181
  | ten : SmallCase 10 71544 708 954 245 0.016225 0.150

variable {M A H R : ℕ} {e L : ℝ}

lemma SmallCase.size (c : SmallCase n M A H R e L) : 6 ≤ n ∧ Even n := by
  cases c <;> norm_num

lemma SmallCase.scalar (c : SmallCase n M A H R e L) :
    ((n:ℝ)-1)/n * (M/100000:ℝ)^2 - ((n:ℝ)-2)/(2*(n-1)) ≤ e := by
  cases c <;> norm_num

lemma SmallCase.target (c : SmallCase n M A H R e L) :
    2 / π < pn n ^ 2 * (n + (M/100000:ℝ)^2) := by
  apply lt_of_le_of_lt (show 2 / π ≤ (2 : ℝ)/3.14159265 from
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20]))
  cases c <;> norm_num [pn, Nat.choose]

lemma SmallCase.phase (c : SmallCase n M A H R e L) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1)
    (hw : Deficit a b (M/100000)) :
    1 - 21.8*e ≤ E (fun x y => cos (2*π / scale n (dot a a) * form a b x y)) := by
  have hn : 4 ≤ n := le_trans (by decide) c.size.1
  exact phase_mean hn ((inverse_moment hn c.size.2 ha hv hw.mean.le).trans c.scalar)

end
end Halfspace.Y
