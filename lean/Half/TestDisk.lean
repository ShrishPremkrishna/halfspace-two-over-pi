import Half.TestNormalize

/-! # Linear bounds on a disk cut by a half-plane

A rectangle of the shift table uses either the full disk of projections
or the segment cut off by an upper bound A for its first coordinate.
The second test uses squares only and accepts outward rounding of U.
-/
namespace Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {b v : Fin n → ℝ}

lemma projection_disk (hb : dot b b = 1) (hv : dot v v = 1) (ho : dot b v = 0)
    (u : Fin n → ℝ) :
    dot b u ^ 2 + dot v u ^ 2 ≤ dot u u := by
  have h := dot_self_nonneg (u - (dot b u • b + dot v u • v))
  rw [dot_sub_self,dot_add_right,dot_add_self,dot_smul_left,dot_smul_left,
    dot_smul_left,dot_smul_right,dot_smul_right,dot_smul_right,dot_smul_right,
    dot_smul_right,hb,hv,ho,dot_comm u b,dot_comm u v] at h
  linarith only [h]

def DiskTest (j y z A U : ℝ) : Prop :=
  (0 ≤ U ∧ j*(y^2+z^2) ≤ U^2) ∨
  (y*A ≤ U ∧ (y^2+z^2)*A ≤ y*U ∧ (j-A^2)*z^2 ≤ (U-y*A)^2)

lemma disk_le {α β j y z A U : ℝ} (hj : α^2+β^2 ≤ j)
    (hy : 0 ≤ y) (ha : α ≤ A) (ht : DiskTest j y z A U) :
    y*α+z*β ≤ U := by
  rcases ht with ⟨hp,h⟩|⟨hp,hs,h⟩
  · apply le_of_sq_le_sq _ hp
    linarith only [h,sq_nonneg (y*β-z*α),
      mul_le_mul_of_nonneg_right hj (show 0 ≤ y^2+z^2 by positivity)]
  rw [add_comm,← le_sub_iff_add_le]
  apply le_of_sq_le_sq _ (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ha hy).trans hp))
  have hg := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ha)
  linarith only [h,hg,mul_nonneg (sq_nonneg (A-α)) (show 0 ≤ y^2+z^2 by positivity),
    mul_le_mul_of_nonneg_right hj (sq_nonneg z)]

lemma squared_shift (hb : dot b b = 1) (hv : dot v v = 1) (ho : dot b v = 0)
    (x z : ℝ) : dot (x • b + z • v) (x • b + z • v) = x^2+z^2 := by
  rw [dot_add_self,dot_smul_left,dot_smul_left,dot_smul_left,dot_smul_right,
    dot_smul_right,dot_smul_right,hb,hv,ho]
  ring

end
end Halfspace.Two.Test
