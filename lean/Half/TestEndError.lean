import Half.TestEndArea

/-! # Three integrated errors on the last quarter -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {t : ℝ}

lemma bell_grid (x : ℤ) : bell (micro x) ≤ pico (upperExp (x^2)) := by
  have h := upperExp_valid (sq_nonneg x)
  rw [show pico (x^2) = micro x ^ 2 by unfold pico micro; push_cast; ring] at h
  exact h

lemma end_cost_half : endCost 0.5 ≤ 0.000003 := by
  have h₁ := (bell_grid 5500000).trans
    (show pico (upperExp (5500000^2)) ≤ pico 271000 by
      exact div_le_div_of_nonneg_right (by exact_mod_cast
        (by decide +kernel : upperExp (5500000^2) ≤ 271000)) (by norm_num))
  have h₂ := (bell_grid 6466000).trans
    (show pico (upperExp (6466000^2)) ≤ pico 1000 by
      exact div_le_div_of_nonneg_right (by exact_mod_cast
        (by decide +kernel : upperExp (6466000^2) ≤ 1000)) (by norm_num))
  norm_num [endCost,micro,pico] at h₁ h₂ ⊢
  linarith

lemma arc_shift_half (k : Fin n → ℤ) (ht : 6 ≤ arcEnd k t) :
    |phi (t • vec k)| ≤ bell (arcEnd k t-0.5) := by
  refine (distance_bound _).trans (le_trans ?_ (bell_anti (by linarith : 0 ≤ arcEnd k t-0.5)
    (show arcEnd k t-0.5 ≤ arcEnd k t by linarith)))
  rw [bell,arcEnd,sq_sqrt (show 0 ≤ distanceSq _ from dot_self_nonneg _)]

structure EndBounds (k : Fin n → ℤ) : Prop where
  large : 162 ≤ mass k
  even : EvenForm k
  ratio : ∑ i, vec k i ^ 4 ≤ 4.2*mass k
  odd : 24 ≤ odds k

namespace EndBounds
variable (h : EndBounds k)
include h

lemma end_min (ht : t ∈ Set.Icc (π/4) (π/2)) : 6 ≤ arcEnd k t :=
  (le_max_left _ _).trans (arc_end_min h.large h.ratio h.odd ht)

lemma end_phi :
    -0.000003 ≤ √(mass k)*(∫ t in π/4..π/2, phi (t • vec k)) := by
  have hc := continuous_phi (vec k)
  have he := end_area h.large h.ratio h.odd (by norm_num : (0.5:ℝ) ≤ 2.05)
    (by norm_num : (0:ℝ) ≤ 1) (hc.neg.intervalIntegrable _ _) (fun t ht => by
      rw [one_mul]; exact (neg_le_abs _).trans (arc_shift_half k (h.end_min ht)))
  simp only [Pi.neg_apply,integral_neg] at he
  linarith only [he,end_cost_half]

lemma end_gain :
    -0.000006 ≤ √(mass k)*(∫ t in π/4..π/2, gainIntegrand k t) := by
  have hi := sub_arc (gain_inversion h.even (by linarith only [h.large])).integrable
    (by positivity : 0 ≤ π/4) (by linarith [pi_pos] : π/4 ≤ π/2) le_rfl
  have hf (t : ℝ) (ht : t ∈ Set.Icc (π/4) (π/2)) :
      -gainIntegrand k t ≤ 2*bell (arcEnd k t-0.5) := by
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht.2 ht.1
    rw [sin_pi_div_four] at hs
    have hh : 0.5 ≤ sin t^2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs 2)
      rw [div_pow,sq_sqrt (by norm_num)]; norm_num
    have he := (le_abs_self _).trans (arc_shift_half k (h.end_min ht))
    rw [gainIntegrand,← neg_div,div_le_iff₀ (by linarith)]
    linarith only [he,show 0 ≤ |cos t|^(mass k) by positivity,
      mul_le_mul_of_nonneg_left hh (bell_pos (arcEnd k t-0.5)).le]
  have he := end_area h.large h.ratio h.odd (by norm_num) (by norm_num) hi.neg hf
  simp only [Pi.neg_apply,integral_neg] at he
  linarith only [he,end_cost_half]

lemma end_drift (hv : dot v v = 1) :
    √(mass k)*|∫ t in π/4..π/2, driftIntegrand k v t| ≤ 0.000042 := by
  have hi := sub_arc (drift_inversion h.even v).integrable
    (by positivity : 0 ≤ π/4) (by linarith [pi_pos] : π/4 ≤ π/2) le_rfl
  have hf (t : ℝ) (ht : t ∈ Set.Icc (π/4) (π/2)) :
      |driftIntegrand k v t| ≤ 13.76*bell (arcEnd k t-0.5) := by
    let x := arcEnd k t
    have hx : 6 ≤ x := h.end_min ht
    have ht' : 0.5 ≤ t := by linarith [pi_gt_three,ht.1]
    have hw : x*bell x ≤ 2*bell (x-0.5) := by
      have hz : x ≤ 2*exp (x/2-0.125) := by linarith only [add_one_le_exp (x/2-0.125)]
      refine (mul_le_mul_of_nonneg_right hz (bell_pos _).le).trans_eq ?_
      rw [mul_assoc,bell,bell,← exp_add]; congr 2; ring
    refine (cot_bound (by linarith) ht.2).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have hd := drift_major (k := k) (t := t) hv (by linarith : 1 ≤ x)
      (sq_sqrt (show 0 ≤ distanceSq (t • vec k) from dot_self_nonneg _)).le
    change _ ≤ 13.76*bell (x-0.5)*t
    linarith only [hd,hw,mul_le_mul_of_nonneg_left ht' (bell_pos (x-0.5)).le]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs (by linarith [pi_pos]))
    (sqrt_nonneg _)).trans ?_
  refine (end_area h.large h.ratio h.odd (by norm_num) (by norm_num) hi.abs hf).trans ?_
  linarith only [end_cost_half]

end EndBounds
end
end Halfspace.Two.Test
