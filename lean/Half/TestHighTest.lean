import Half.TestHighShift

/-! # Assembly of the high-ratio estimates -/
namespace Halfspace.Two.Test.HighData
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R L z J B : ℝ}
variable (h : HighData k R)
include h

lemma high_test (hz : 1.1 ≤ z) (hz' : z ≤ 1.3) (hj : 0 ≤ J) (hb : 0 ≤ B)
    (hl : 0 ≤ L) (ha : ArcPrice k z L)
    (hs : ∀ v, dot (vec k) v = 0 → dot v v = 1 → shifted k v z ≤ J+L)
    (hd : ∀ v, dot (vec k) v = 0 → dot v v = 1 →
      √(mass k)*|∫ t in (0:ℝ)..0.4, driftIntegrand k v t| ≤ B*area)
    (hm : 0.496 + 0.70/(0.725*z)*(J+L) + 0.70*(B+0.26*L) <
      0.0816*(R-1)+0.70/(0.725*z)*0.9869-0.0034-0.054*L) :
    Stable k 0.70 := by
  have hp : 0 < z := by linarith
  have hu : (0.4:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  refine uniform_test (by linarith only [h.large]) h.even hp (by positivity)
    (show 0 ≤ B+0.26*L by positivity) hs ?_ ?_
  · intro v ho hv
    have hi := (drift_inversion h.even v).integrable
    have he := ha (by norm_num : (0:ℝ) ≤ 0.26) hi.neg (outside_drift k hv hz hz')
    simp only [Pi.neg_apply,integral_neg] at he
    apply le_of_mul_le_mul_right _ area_pos
    rw [bracket_area h.pos,← integral_add_adjacent_intervals
      (sub_arc hi le_rfl (by norm_num) hu) (sub_arc hi (by norm_num) hu le_rfl)]
    have hx := (mul_le_mul_of_nonneg_left (neg_le_abs _) (sqrt_nonneg _)).trans (hd v ho hv)
    linarith only [he,hx]
  have hc : 0 ≤ 0.70/(0.725*z) := by positivity
  have ht : 0.70/(0.725*z) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hi := combined_integrable (k := k) (by linarith only [h.large]) h.even (0.70/(0.725*z))
  have he := ha (by norm_num : (0:ℝ) ≤ 0.054) hi.neg (outside_gain k hc ht hz hz')
  simp only [Pi.neg_apply,integral_neg] at he
  apply lt_of_mul_lt_mul_right _ area_pos.le
  rw [bracket_area h.pos,← integral_add_adjacent_intervals
    (sub_arc hi le_rfl (by norm_num) hu) (sub_arc hi (by norm_num) hu le_rfl)]
  linarith only [he,h.central_mean hc ht,mul_lt_mul_of_pos_right hm area_pos]

lemma first_shift (hr : R ≤ 5) (ha : ArcPrice k 1.3 L) (v : Fin n → ℝ)
    (ho : dot (vec k) v = 0) (hv : dot v v = 1) : shifted k v 1.3 ≤ 0.4345+L := by
  have he : micro highFirst.z = 1.3 := by norm_num [micro,highFirst]
  rw [← he] at ha ⊢
  rw [← show micro highFirst.J = 0.4345 by norm_num [micro,highFirst]]
  apply h.shift highFirst_entry rfl _ _ _ _ _ _ _ ha ho hv
  all_goals norm_num [micro,highFirst]
  all_goals linarith only [hr]

lemma last_shift (ha : ArcPrice k 1.1 L) (v : Fin n → ℝ)
    (ho : dot (vec k) v = 0) (hv : dot v v = 1) : shifted k v 1.1 ≤ 0.5535+L := by
  have he : micro highLast.z = 1.1 := by norm_num [micro,highLast]
  rw [← he] at ha ⊢
  rw [← show micro highLast.J = 0.5535 by norm_num [micro,highLast]]
  apply h.shift highLast_entry rfl _ _ _ _ _ _ _ ha ho hv
  all_goals norm_num [micro,highLast]
  all_goals linarith only [h.hi]

end
end Halfspace.Two.Test.HighData
