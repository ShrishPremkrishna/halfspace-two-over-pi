import Half.SelGap

/-! # Fourth moment of a near integer vector, Select (4.3) -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}

def length (v : Fin n → ℝ) := √(dot v v)

lemma length_nonneg (v : Fin n → ℝ) : 0 ≤ length v := sqrt_nonneg _

lemma length_sq (v : Fin n → ℝ) : length v ^ 2 = dot v v := sq_sqrt (dot_self_nonneg _)

lemma length_triangle (v w : Fin n → ℝ) : length (v+w) ≤ length v + length w := by
  apply le_of_sq_le_sq _ (add_nonneg (length_nonneg _) (length_nonneg _))
  rw [length_sq, add_sq, length_sq, length_sq, dot_add_self]
  have h : dot v w ≤ length v * length w := (le_abs_self _).trans (abs_dot_le _ _)
  linarith

lemma length_scale {t : ℝ} (ht : 0 ≤ t) (v : Fin n → ℝ) :
    length (t • v) = t * length v := by
  refine (sq_eq_sq₀ (length_nonneg _) (mul_nonneg ht (length_nonneg _))).mp ?_
  rw [mul_pow, length_sq, length_sq, dot_smul_left, dot_smul_right]
  ring

lemma length_mul {v w : Fin n → ℝ} {H : ℝ} (hH : 0 ≤ H) (hu : ∀ i, |v i| ≤ H) :
    length (v*w) ≤ H * length w := by
  apply le_of_sq_le_sq _ (mul_nonneg hH (length_nonneg _))
  rw [mul_pow, length_sq, length_sq, dot_self_eq, dot_self_eq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.mul_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hu i).trans (le_abs_self H))) (sq_nonneg _)

lemma length_square (w : Fin n → ℝ) : length (w*w) ≤ dot w w := by
  rw [← length_sq, sq]
  apply length_mul (length_nonneg _)
  intro i
  rw [length, ← sqrt_sq_eq_abs]
  rw [dot_self_eq]
  exact sqrt_le_sqrt <| single_le_sum (f := fun j => w j^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma length_fourth (w : Fin n → ℝ) :
    length (w*w)^2 = ∑ i, w i^4 := by
  rw [length_sq, dot_self_eq]
  exact sum_congr rfl fun i _ => by rw [Pi.mul_apply]; ring

lemma ratio_numerator {H b : ℝ} (ha : dot a a = 1) (he : beta a = b^2)
    (hb : 0 ≤ b) (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) (hs : 0 < score a k) :
    length (vec k * vec k) ≤ score a k ^2*b + 2*score a k*H*radius a k + radius a k^2 := by
  let w := -residual a k
  have hw : dot w w = radius a k^2 := by
    rw [← residual_sq ha, dot_self_eq, dot_self_eq]
    simp [w]
  have hr : length w = radius a k := by rw [length, hw, sqrt_sq (radius_nonneg _ _)]
  have hβ : length (a*a) = b :=
    (sq_eq_sq₀ (length_nonneg _) hb).mp ((length_fourth a).trans he)
  have hvec : vec k * vec k =
      (score a k)^2 • (a*a) + (2*score a k) • (a*w) + w*w := by
    funext i
    simp only [w, residual, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvec]
  refine (length_triangle _ _).trans (add_le_add ((length_triangle _ _).trans ?_)
    ((length_square w).trans_eq hw))
  rw [length_scale (sq_nonneg _), length_scale (by positivity), hβ, mul_assoc (2*score a k)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((length_mul hH hu).trans_eq (congrArg (H * ·) hr)) (by positivity))

theorem ratio_upper {H b : ℝ} (ha : dot a a = 1) (he : beta a = b^2)
    (hb : 0 ≤ b) (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) (hs : 0 < score a k) :
    ratio k ≤ (b*score a k + 2*H*radius a k + radius a k^2/score a k)^2 := by
  have hm := mass_pos_of_score hs
  rw [ratio, ← length_fourth, div_le_iff₀ hm]
  have h := ratio_numerator ha he hb hH hu hs
  refine le_trans (pow_le_pow_left₀ (length_nonneg _) h 2) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (score_sq ha k) (sq_nonneg _))
  rw [← mul_pow]
  apply le_of_eq
  congr 1
  field_simp

end
end Halfspace.Two.Sel
