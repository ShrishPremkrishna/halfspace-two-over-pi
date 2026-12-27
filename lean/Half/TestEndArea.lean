import Half.TestEndFloor

/-! # Integrating the last quarter with a constant and a Gaussian tail -/
namespace Halfspace.Two.Test
open Real intervalIntegral
open MeasureTheory (volume)
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {a b c z C : ℝ}

lemma affine_tail (ha : 0 < a*c-z) (hb : a ≤ b) (hc : 0 < c) :
    (∫ t in a..b, bell (t*c-z)) ≤ bell (a*c-z)/((a*c-z)*c) := by
  rw [integral_comp_mul_right (fun x => bell (x-z)) hc.ne',smul_eq_mul,
    integral_comp_sub_right bell,← div_eq_inv_mul,← div_div]
  exact div_le_div_of_nonneg_right (bell_tail ha (by gcongr)) hc.le

def endCost (z : ℝ) := 9*bell (6-z)+bell (9*0.774-z)/((9*0.774-z)*0.774)

lemma end_integral (hb : 9 ≤ b) (hz : z ≤ 2.05) :
    (∫ t in (0:ℝ)..b, bell (max 6 (t*0.774)-z)) ≤ endCost z := by
  have hf : Continuous fun t : ℝ => bell (max 6 (t*0.774)-z) := by fun_prop
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 9) (hf.intervalIntegrable 9 b)]
  unfold endCost
  apply add_le_add
  · rw [show 9*bell (6-z) = ∫ _ in (0:ℝ)..9, bell (6-z) by simp [integral_const]]
    exact integral_mono_on (by norm_num) (hf.intervalIntegrable _ _) intervalIntegrable_const
      fun t _ => bell_anti (by linarith) (by gcongr; exact le_max_left _ _)
  refine le_trans ?_ (affine_tail (by linarith) hb (by norm_num))
  apply integral_mono_on hb (hf.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => bell (t*0.774-z)).intervalIntegrable _ _)
  intro t ht
  exact bell_anti (by linarith [ht.1]) (by gcongr; exact le_max_right _ _)

def arcEnd (k : Fin n → ℤ) (t : ℝ) := √(distanceSq (t • vec k))

lemma arc_end_min (hd : 162 ≤ mass k) (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k)
    (hq : 24 ≤ odds k) {t : ℝ} (ht : t ∈ Set.Icc (π/4) (π/2)) :
    max 6 ((√(mass k)*(π/2-t))*0.774) ≤ arcEnd k t := by
  have hu : 0 ≤ π/2-t := sub_nonneg.mpr ht.2
  have ha : π/2-t ≤ π/4 := by linarith [ht.1]
  have he := end_floor hu ha hd hr hq
  have hm := quarter_last hu ha hr
  rw [sub_sub_cancel] at he hm
  have hp : 0 < mass k := by linarith
  unfold arcEnd
  apply max_le
  · exact (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  apply (le_sqrt (by positivity) (by linarith)).mpr
  rw [mul_pow,mul_pow,sq_sqrt hp.le]
  linarith only [hm,mul_nonneg hp.le (sq_nonneg (π/2-t))]

lemma end_area (hd : 162 ≤ mass k) (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k)
    (hq : 24 ≤ odds k) (hz : z ≤ 2.05) (hc : 0 ≤ C)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume (π/4) (π/2))
    (hf : ∀ t ∈ Set.Icc (π/4) (π/2), f t ≤ C*bell (arcEnd k t-z)) :
    √(mass k) * (∫ t in π/4..π/2, f t) ≤ C*endCost z := by
  let g := fun t : ℝ => bell (max 6 (t*0.774)-z)
  have hg : Continuous g := by unfold g; fun_prop
  have hp : 0 < mass k := by linarith
  have hs := sqrt_pos.mpr hp
  have hh : 9 ≤ √(mass k)*(π/4) := by
    have hm : 12 ≤ √(mass k) := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
    nlinarith only [hm,pi_gt_three]
  have hb : Continuous fun t => C*g (√(mass k)*(π/2-t)) := by fun_prop
  have he := integral_mono_on (by linarith [pi_pos] : π/4 ≤ π/2) hi
    (hb.intervalIntegrable _ _) (fun t ht => (hf t ht).trans (mul_le_mul_of_nonneg_left
      (bell_anti (by have := le_max_left (6:ℝ) ((√(mass k)*(π/2-t))*0.774); linarith)
        (sub_le_sub (arc_end_min hd hr hq ht) (le_refl z))) hc))
  refine (mul_le_mul_of_nonneg_left he hs.le).trans ?_
  rw [integral_const_mul,integral_comp_sub_left (fun x => g (√(mass k)*x)) (π/2),
    sub_self,show π/2-π/4 = π/4 by ring,integral_comp_mul_left g hs.ne',
    mul_zero,smul_eq_mul,mul_left_comm,mul_inv_cancel_left₀ hs.ne']
  exact mul_le_mul_of_nonneg_left (end_integral hh hz) hc

end
end Halfspace.Two.Test
