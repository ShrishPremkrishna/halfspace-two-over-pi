import Half.TestContact

/-! # A drift certificate independent of the presence of ties

The test may discard the entire nonnegative absolute moment on ties.
In particular it applies when the profile has no ties, where dividing
the drift by their probability would be invalid. -/
namespace Halfspace.Two.Test
open Finset Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {k : Fin n → ℤ}

/-- The numerator of the projected strict first-level vector. -/
lemma list_drift_sq (hw : Matches w g) (he : total g = 2 * center g)
    (hd : 0 < energy g) {v : Fin n → ℝ}
    (ho : dot (vec (block w)) v = 0) (hu : dot v v = 1) :
    (drift (block w) v)^2 ≤ (errSq g : ℝ) / ((energy g : ℝ) * 2^size g)^2 := by
  let c := (first g : ℝ) / (energy g * 2^size g)
  let a := strictVec (block w) - c • vec (block w)
  have hpos : 0 < (energy g : ℝ) := by exact_mod_cast hd
  have ha : dot a a = (errSq g : ℝ) / ((energy g : ℝ) * 2^size g)^2 := by
    rw [dot_self_eq, errSq, ← hw.sum_all _ (by simp [diff]), Int.cast_sum, sum_div]
    apply sum_congr rfl
    intro i _
    simp only [a,c,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hw.strict_eq he,vec,block,diff]
    push_cast
    field_simp
  have h := dot_cs a v
  rw [ha, hu, mul_one] at h
  unfold a at h
  rw [dot_sub_left,dot_smul_left,ho,mul_zero,sub_zero,dot_comm] at h
  unfold strictVec at h
  rw [← Ex_mul_lin] at h
  exact h

def driftGuard (g : Groups) (m : ℕ) (t u : ℤ) : Bool :=
  let A := first g * 1000 * t - m * u
  decide (total g = 2 * center g ∧ 0 < energy g ∧ 0 < t ∧ 0 ≤ u ∧
    errSq g * t^2 ≤ (u * energy g)^2 ∧ 0 < A ∧
    2 * 10^14 * (energy g * 1000^2 + (m : ℤ)^2) * (2^size g * t)^2 <
      314159265358979 * A^2)

private lemma drift_cmp {d m t u M b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (ha : 0 < M * 1000 * t - m * u)
    (hc : 2 * 10^14 * (d * 1000^2 + m^2) * (b * t)^2 <
      314159265358979 * (M * 1000 * t - m * u)^2) :
    √((d + (m / 1000)^2) * (2/π)) < M/b + m/1000 * (-(u / (t*b))) := by
  have he : M/b + m/1000 * (-(u / (t*b))) =
      (M * 1000 * t - m * u) / (1000*t*b) := by field_simp; ring
  rw [he]
  apply (Real.sqrt_lt' (by positivity)).mpr
  have hπ : 314159265358979 ≤ 10^14 * π := by linarith [pi_gt_d20]
  have hh := hc.trans_le (mul_le_mul_of_nonneg_right hπ (sq_nonneg _))
  field_simp
  linarith only [hh]

theorem stable_drift {m : ℕ} {t u : ℤ} (hw : Matches w g)
    (hc : driftGuard g m t u = true) : Stable (block w) ((m : ℝ)/1000) := by
  unfold driftGuard at hc
  obtain ⟨he,hd,ht,hu,herr,ha,hcmp⟩ := of_decide_eq_true hc
  have hd' : 0 < (energy g : ℝ) := by exact_mod_cast hd
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hu' : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  apply of_drift (by rw [hw.energy_eq]; exact hd') (by positivity) le_rfl
    (Y := -((u:ℝ)/(t*2^size g))) (by exact neg_nonpos.mpr (by positivity))
  · rw [hw.first_eq he, hw.energy_eq]
    exact drift_cmp ht' (by positivity) (by exact_mod_cast ha) (by exact_mod_cast hcmp)
  intro v ho hv
  apply neg_le.mp
  apply le_of_sq_le_sq _ (by positivity)
  rw [neg_sq]
  refine (list_drift_sq hw he hd ho hv).trans ?_
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_pow,mul_pow,← mul_assoc,
    ← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast herr) (by positivity)

theorem drift_contact {r : ContactRow} {t u : ℤ}
    (h : Two.Matches k r) (hc : driftGuard (rowGroups r) r.milli t u = true) :
    Stable k ((r.milli : ℝ)/1000) :=
  reflect_stable (stable_drift (matches_row h) hc)

end Halfspace.Two.Test
