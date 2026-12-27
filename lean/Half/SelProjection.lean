import Half.SelCentral
import Half.SelCells

/-! # Integer projections and perpendicular radii for selection -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k l : Fin n → ℤ}

def score (a : Fin n → ℝ) (k : Fin n → ℤ) := dot a (vec k)
def residual (a : Fin n → ℝ) (k : Fin n → ℤ) := score a k • a - vec k
def radius (a : Fin n → ℝ) (k : Fin n → ℤ) := √(mass k - score a k ^ 2)

lemma mass_nonneg (k : Fin n → ℤ) : 0 ≤ mass k := dot_self_nonneg _
lemma radius_nonneg (a : Fin n → ℝ) (k : Fin n → ℤ) : 0 ≤ radius a k := sqrt_nonneg _

lemma score_sq (ha : dot a a = 1) (k : Fin n → ℤ) : score a k ^ 2 ≤ mass k := by
  simpa only [score, mass, ha, one_mul] using dot_cs a (vec k)

lemma radius_sq (ha : dot a a = 1) (k : Fin n → ℤ) :
    radius a k ^ 2 = mass k - score a k ^ 2 := sq_sqrt (sub_nonneg.mpr (score_sq ha k))

lemma residual_sq (ha : dot a a = 1) (k : Fin n → ℤ) :
    dot (residual a k) (residual a k) = radius a k ^ 2 := by
  rw [radius_sq ha, residual, dot_sub_self, dot_smul_left, dot_smul_right, dot_smul_left,
    ha, score, mass]
  ring

lemma vec_sub (k l : Fin n → ℤ) : vec (k-l) = vec k - vec l := by
  ext i
  simp [vec]

lemma score_sub (a : Fin n → ℝ) (k l : Fin n → ℤ) :
    score a (k-l) = score a k - score a l := by rw [score, vec_sub, dot_sub_right]; rfl

lemma residual_sub (a : Fin n → ℝ) (k l : Fin n → ℤ) :
    residual a (k-l) = residual a k - residual a l := by
  rw [residual, score_sub, sub_smul, vec_sub, residual, residual]
  abel

lemma radius_sub (ha : dot a a = 1) (k l : Fin n → ℤ) :
    radius a (k-l) ≤ radius a k + radius a l := by
  have h := abs_dot_le (residual a k) (residual a l)
  rw [residual_sq ha, residual_sq ha, sqrt_sq (radius_nonneg _ _), sqrt_sq (radius_nonneg _ _)] at h
  apply le_of_sq_le_sq _ (add_nonneg (radius_nonneg _ _) (radius_nonneg _ _))
  rw [← residual_sq ha, residual_sub, dot_sub_self, residual_sq ha, residual_sq ha]
  linarith [(abs_le.mp h).1]

lemma abs_sum_vec (k : Fin n → ℤ) : ∑ i, |vec k i| ≤ mass k := by
  rw [mass, dot_self_eq]
  refine sum_le_sum fun i _ => ?_
  unfold vec
  have he : |k i| ≤ k i ^ 2 := by
    rw [← sq_abs]
    have := abs_nonneg (k i)
    rcases eq_or_ne |k i| 0 with h|h
    · simp [h]
    nlinarith [show 1 ≤ |k i| by omega]
  exact_mod_cast he

lemma score_le {H : ℝ} (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) (k : Fin n → ℤ) :
    |score a k| ≤ H * mass k := by
  refine le_trans (abs_sum_le_sum_abs (fun i => a i * vec k i) univ) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_sum_vec k) hH)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by rw [abs_mul]; gcongr; exact hu i

lemma score_fourth (a : Fin n → ℝ) (k : Fin n → ℤ) :
    score a k ^ 4 ≤ beta a * mass k ^ 3 := by
  let w := fun i => |vec k i|
  have hw (i) : 0 ≤ w i := abs_nonneg _
  have hi : |score a k| ≤ ∑ i, |a i| * √(w i) * √(w i) := by
    refine (abs_sum_le_sum_abs (fun i => a i * vec k i) univ).trans_eq ?_
    exact sum_congr rfl fun i _ => by rw [mul_assoc, mul_self_sqrt (hw i), abs_mul]
  have hq := sum_mul_sq_le_sq_mul_sq univ (fun i => |a i| * √(w i)) (fun i => √(w i))
  simp only [mul_pow, sq_abs, sq_sqrt (hw _)] at hq
  have h₁ : score a k ^ 2 ≤ (∑ i, a i^2*w i)*mass k := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans (hq.trans ?_)
    exact mul_le_mul_of_nonneg_left (abs_sum_vec k)
      (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hw i))
  have h₂ := sum_mul_sq_le_sq_mul_sq univ (fun i => a i^2) w
  simp only [w, sq_abs, ← pow_mul, show 2*2 = (4:ℕ) from rfl, ← dot_self_eq (vec k)] at h₂
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
  rw [mul_pow, show mass k^3 = mass k * mass k^2 by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

lemma mass_even (he : (∑ i, k i) % 2 = 0) : ∃ d : ℕ, mass k = 2*d := by
  let m := ∑ i, k i ^ 2
  have hp : m % 2 = 0 := by
    have h : m ≡ ∑ i, k i [ZMOD 2] := by
      refine Int.ModEq.sum fun i _ => ?_
      rw [Int.ModEq, pow_two, Int.mul_emod]
      have h : k i % 2 = 0 ∨ k i % 2 = 1 := by omega
      rcases h with h|h <;> rw [h] <;> norm_num
    exact (show m % 2 = _ from h).trans he
  have hn : 0 ≤ m := sum_nonneg fun i _ => sq_nonneg _
  refine ⟨(m/2).toNat, ?_⟩
  have h : m = 2*((m/2).toNat:ℤ) := by omega
  rw [mass, dot_self_eq]
  unfold vec
  unfold m at *
  exact_mod_cast h

end
end Halfspace.Two.Sel
