import Half.TestRegion

/-! # The retained coordinates give a bound throughout the shifted arc -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {b v : Fin n → ℝ} {X W x t z : ℝ}

structure Retained (b : Fin n → ℝ) (W X : ℝ) where
  subset : Finset (Fin n)
  weight : W^2 ≤ ∑ i ∈ subset, b i ^ 2
  short : ∀ i ∈ subset, X*|b i| ≤ π/2

private lemma dist_short {a : ℝ} (ha : |a| ≤ π/2) (m : ℤ) :
    |a| ≤ |a-π*m| := by
  by_cases hm : m = 0
  · simp [hm]
  have hh : π ≤ |π*m| := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact le_mul_of_one_le_right pi_pos.le (by exact_mod_cast Int.one_le_abs hm)
  have h := abs_sub a (a-π*m)
  rw [sub_sub_cancel] at h
  linarith

private lemma restricted_cs (S : Finset (Fin n)) (a u : Fin n → ℝ) :
    ∑ i ∈ S, |a i| * |u i| ≤ √(∑ i ∈ S, a i^2) * √(dot u u) := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => |a i|) (fun i => |u i|)
  simp only [sq_abs] at h
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),sq_sqrt (dot_self_nonneg _),dot_self_eq]
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _))

lemma Retained.distance (h : Retained b W X) (hw : 0 < W) (hv : dot v v = 1)
    (hz : 0 ≤ z) (ht : |t| ≤ X) :
    |t| * W-z ≤ √(distanceSq (t • b + z • v)) := by
  let B := t • b + z • v
  let u := B - π • vec (nearest B)
  let A := ∑ i ∈ h.subset, b i ^ 2
  have ha : W ≤ √A := (le_sqrt hw.le ((sq_nonneg W).trans h.weight)).mpr h.weight
  have hs (i : Fin n) (hi : i ∈ h.subset) : |t| * |b i| ≤ |u i| + z*|v i| := by
    rw [← abs_mul]
    refine (dist_short (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right ht
      (abs_nonneg _)).trans (h.short i hi)) (nearest B i)).trans ?_
    have he : t*b i-π*(nearest B i) = u i-z*v i := by
      change _ = (t*b i+z*v i-π*(nearest B i))-z*v i
      ring
    rw [he]
    simpa only [abs_mul,abs_of_nonneg hz] using abs_sub (u i) (z*v i)
  have hg : |t| * A ≤ √A * √(dot u u) + z*(√A * 1) := by
    have h₁ := restricted_cs h.subset b u
    have h₂ := restricted_cs h.subset b v
    rw [hv,sqrt_one] at h₂
    refine le_trans ?_ (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hz))
    unfold A
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (hs i hi) (abs_nonneg (b i))
    rw [← sq_abs (b i)]
    linarith only [hh]
  rw [sub_le_iff_le_add]
  refine (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ (hw.trans_le ha)
  change |t| * √A * √A ≤ (√(dot u u)+z)*√A
  rw [mul_assoc,mul_self_sqrt ((sq_nonneg W).trans h.weight)]
  linarith only [hg]

lemma Retained.squared (h : Retained b W X) (hw : 0 < W) (hv : dot v v = 1)
    (hz : 0 ≤ z) (ht : |t| ≤ X) (hx : x ≤ |t|) :
    (max 0 (x*W-z))^2 ≤ distanceSq (t • b + z • v) := by
  have he := h.distance hw hv hz ht
  have hh := max_le (sqrt_nonneg _) ((sub_le_sub (mul_le_mul_of_nonneg_right hx hw.le) (le_refl z)).trans he)
  exact (pow_le_pow_left₀ (le_max_left _ _) hh 2).trans_eq (sq_sqrt (dot_self_nonneg _))

end
end Halfspace.Two.Test
