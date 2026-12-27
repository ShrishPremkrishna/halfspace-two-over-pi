import Half.TestOuterMass

/-! # A single retained arc for blocks of low fourth moment

The lower estimate uses a quarter-period cutoff for the largest
coordinate. Beyond it the original ones control both unshifted integrals.
-/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {a b c t : ℝ}

def ones (k : Fin n → ℤ) := univ.filter fun i => (k i).natAbs = 1

lemma ones_distance (ht : 0 ≤ t) (hu : t ≤ π/2)
    (h : c^2 ≤ ((ones k).card : ℝ)) : (t*c)^2 ≤ distanceSq (t • vec k) := by
  have h₁ (i : Fin n) (hi : i ∈ ones k) : |(t • vec k) i| = t := by
    have hh := (mem_filter.mp hi).2
    have he : |vec k i| = 1 := by
      simpa [vec] using (show ((k i).natAbs:ℝ) = 1 by exact_mod_cast hh)
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,he,abs_of_nonneg ht,mul_one]
  have h₂ (i : Fin n) (hi : i ∈ ones k) : t ≤ dpi ((t • vec k) i) := by
    let y := (t • vec k) i
    let j := round (y/π)
    change t ≤ |y-π*j|
    have hy : |y| = t := h₁ i hi
    by_cases hj : j = 0
    · simp [hj,hy]
    have hp : π ≤ |π*j| := by
      rw [abs_mul,abs_of_pos pi_pos]
      exact le_mul_of_one_le_right pi_pos.le (by exact_mod_cast Int.one_le_abs hj)
    have hh := abs_sub y (y-π*j)
    rw [sub_sub_cancel,hy] at hh
    linarith
  rw [distance_eq,mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg t)).trans ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun i hi => pow_le_pow_left₀ ht (h₂ i hi) 2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))

lemma ones_gaussian (ht : 0 ≤ t) (hu : t ≤ π/2)
    (h : c^2 ≤ ((ones k).card : ℝ)) : |phi (t • vec k)| ≤ bell (t*c) :=
  (distance_bound _).trans (exp_le_exp.mpr (by linarith only [ones_distance ht hu h]))

lemma bracket_area (hd : 0 < mass k) (f : ℝ → ℝ) :
    bracket k f * area = √(mass k) * ∫ t in (0:ℝ)..π/2, f t := by
  unfold bracket
  field_simp
  linarith only [congrArg (· * (∫ t in (0:ℝ)..π/2, f t)) (scale_area hd)]

lemma long_drift (hd : 0 < mass k) (he : EvenForm k)
    (ho : dot (vec k) v = 0) (hv : dot v v = 1)
    (ha : 0 < a) (hu : a ≤ π/2) (hb : ∀ i, a * |vec k i| ≤ 1.77)
    (hp : 0 < b) (hm : ∀ i, b^2 ≤ mass k-vec k i ^ 2) (r : ℝ)
    (hc : 0 < c) (hl : 1 ≤ a*c) (hw : c^2 ≤ ((ones k).card : ℝ)) :
    |normFactor k * drift k v| * area ≤ driftCost k r b * area +
      3.44 * √(mass k) * (bell (a*c)/(a*c)) := by
  have hf := drift_inversion he v
  have h₁ := central_drift hd he ho hv ha.le hu hb hp hm r
  have h₂ := drift_tail he hv ha hu le_rfl hc hl (fun t ht =>
    ones_distance (ha.le.trans ht.1) ht.2 hw)
  rw [← hf.normalize k,← abs_of_pos area_pos,← abs_mul,bracket_area hd,abs_mul,
    abs_of_nonneg (sqrt_nonneg _),abs_of_pos area_pos,
    ← integral_add_adjacent_intervals (sub_arc hf.integrable le_rfl ha.le hu)
      (sub_arc hf.integrable ha.le hu le_rfl)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sqrt_nonneg _)).trans ?_
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (mass k))]

lemma long_gain (hd : 162 ≤ mass k) (he : EvenForm k) (ha : 0 < a) (hu : a ≤ 1.57)
    (hb : ∀ i, a*|vec k i| ≤ 1.57) {L : ℝ}
    (hp : 0 ≤ L) (hl : L ≤ (∑ i, vec k i ^ 4) - mass k)
    (hc : 0 < c) (hw : c^2 ≤ ((ones k).card : ℝ)) :
    L/(12*mass k) * (secondFactor (mass k) a - 15*L/(24*mass k^2)*area) -
      √(mass k)*(bell (a*c)/(a*c*c)/sin a^2) ≤
      (normFactor k * F (vec k) - mass k + 0.251) * area := by
  have hd' : 1 < mass k := by linarith
  have hu' : a ≤ π/2 := by linarith [pi_gt_d6]
  have h₁ := central_gain hd he ha hu hb hp hl
  have h₂ := mass_loss_tail hd' he ha hu' le_rfl (le_refl 0) (by norm_num) hc
    (fun t ht => ones_gaussian (ha.le.trans ht.1) ht.2 hw)
  simp only [combined,zero_mul,add_zero] at h₂
  have hf := gain_inversion he hd'
  have hx := bracket_area (by linarith : 0 < mass k) (gainIntegrand k)
  rw [hf.normalize k,← integral_add_adjacent_intervals
    (sub_arc hf.integrable le_rfl ha.le hu') (sub_arc hf.integrable ha.le hu' le_rfl)] at hx
  linarith only [h₁,hx,mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (mass k)),
    mul_le_mul_of_nonneg_right (wallis_flat hd) area_pos.le]

end
end Halfspace.Two.Test
