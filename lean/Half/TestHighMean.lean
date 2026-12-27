import Half.TestHighCut

/-! # The unshifted integrals through 0.4 radians -/
namespace Halfspace.Two.Test.HighData
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R r : ℝ}
variable (h : HighData k R)
include h

lemma first_gaussian (t : ℝ) (ht : t ∈ Set.Icc (highA (mass k)) (highB (mass k))) :
    |phi (t • vec k)| ≤ bell (t * √(mass k)) := by
  have he := partial_gaussian (t • vec k) (fun i => (t*vec k i)^2) univ
    (fun i => gaussian_cos (by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (h.angles.1.le.trans ht.1)]
      exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (h.limits i).2))
  simp only [mul_pow,← mul_sum,← dot_self_eq] at he
  rw [bell,mul_pow,sq_sqrt h.pos.le]
  exact he

lemma central_distance (t : ℝ) (ht : t ∈ Set.Icc (highB (mass k)) 0.4) :
    (t*highRate (mass k))^2 ≤ distanceSq (t • vec k) := by
  have hh := distance_central (h.fourth.le.trans
    (mul_le_mul_of_nonneg_right h.hi h.pos.le)) t
  refine le_trans ?_ hh
  have hp := h.angles.1.le.trans (h.angles.2.1.trans ht.1)
  have hc := pow_le_pow_left₀ hp ht.2 2
  rw [highRate,mul_pow,mul_pow,sq_sqrt h.pos.le]
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg h.pos.le (sq_nonneg t)),
    mul_nonneg h.pos.le (sq_nonneg t)]

lemma gain_inner :
    0.0816*(R-1)*area ≤ √(mass k)*(∫ t in (0:ℝ)..highA (mass k), gainIntegrand k t) := by
  have hp := h.pos
  have hn := sub_nonneg.mpr h.lo
  have hg := central_gain (k := k) (by linarith only [h.large]) h.even h.angles.1
    (by linarith only [h.angles.2.1,h.angles.2.2]) (fun i => (h.limits i).1)
    (mul_nonneg hn hp.le) (by rw [h.fourth]; linarith)
  rw [show (R-1)*mass k/(12*mass k) = (R-1)/12 by field_simp] at hg
  refine le_trans ?_ hg
  linarith only [mul_le_mul_of_nonneg_left (high_factor h.large h.cuts.1 h.hi) hn]

lemma mass_inner :
    0.9869*area ≤ √(mass k)*(∫ t in (0:ℝ)..highA (mass k), phi (t • vec k)) := by
  have he := central_mass h.pos h.angles.1 (fun i => (h.limits i).1)
    (by norm_num : (0:ℝ) ≤ 0.026) (by
      rw [h.fourth]
      linarith only [mul_le_mul_of_nonneg_right h.hi h.pos.le,
        mul_le_mul_of_nonneg_left h.large h.pos.le,h.pos])
  exact le_trans (by linarith only [(high_tail h.cuts.1).2,high_area]) he

lemma combined_inner (hr : 0 ≤ r) :
    (0.0816*(R-1)+r*0.9869)*area ≤
      √(mass k)*(∫ t in (0:ℝ)..highA (mass k), combined k r t) := by
  have hi := sub_arc (gain_inversion h.even (by linarith only [h.large])).integrable
    le_rfl h.angles.1.le (by linarith only [h.angles.2.1,h.angles.2.2,pi_gt_three])
  unfold combined
  rw [integral_add hi (((continuous_phi (vec k)).intervalIntegrable _ _).const_mul r),
    integral_const_mul]
  linarith only [h.gain_inner,mul_le_mul_of_nonneg_left h.mass_inner hr]

lemma central_mean (hr : 0 ≤ r) (hr' : r ≤ 2) :
    (0.0816*(R-1)+r*0.9869-0.0034)*area ≤
      √(mass k)*(∫ t in (0:ℝ)..0.4, combined k r t) := by
  have hp := h.pos
  have hd : 1 < mass k := by linarith only [h.large]
  have hu : (0.4:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  obtain ⟨ha,hab,hb⟩ := h.angles
  have hbp := ha.trans_le hab
  obtain ⟨hx,hy,hx',hy'⟩ := h.cuts
  rw [mul_comm] at hx
  have hc : 0 < highRate (mass k) := by unfold highRate; positivity
  have hm := mass_loss_tail hd h.even ha hab (hb.trans hu) hr hr'
    (sqrt_pos.mpr hp) h.first_gaussian
  have hn := mass_loss_tail hd h.even hbp hb hu hr hr' hc fun t ht =>
    (distance_bound _).trans (exp_le_exp.mpr (by linarith only [h.central_distance t ht]))
  have h₁ := high_sin_cost (d := mass k) ha (hab.trans hb) (sqrt_pos.mpr hp) hx
    (by linarith only [hx']) (by linarith only [sqrt_nonneg (mass k)])
  have h₂ := high_sin_cost (d := mass k) hbp hb hc hy (by linarith only [hy'])
    (by unfold highRate; linarith only [sqrt_nonneg (mass k)])
  have hi := combined_integrable hd h.even r
  rw [← integral_add_adjacent_intervals (sub_arc hi le_rfl hbp.le (hb.trans hu))
    (sub_arc hi hbp.le hb hu),← integral_add_adjacent_intervals
      (sub_arc hi le_rfl ha.le (hab.trans (hb.trans hu))) (sub_arc hi ha.le hab (hb.trans hu))]
  linarith only [h.combined_inner hr,h₁,h₂,mul_le_mul_of_nonneg_left hm (sqrt_nonneg (mass k)),
    mul_le_mul_of_nonneg_left hn (sqrt_nonneg (mass k))]

lemma central_error {v : Fin n → ℝ} (hv : dot v v = 1) :
    √(mass k)*|∫ t in highB (mass k)..0.4, driftIntegrand k v t| ≤ 0.0045*area := by
  have hp := h.pos
  have hc : 0 < highRate (mass k) := by unfold highRate; positivity
  have ha := h.angles.1.trans_le h.angles.2.1
  have hy := h.cuts.2.1
  have he := drift_tail h.even hv ha h.angles.2.2 (by linarith only [pi_gt_three])
    hc (by linarith only [hy]) h.central_distance
  refine (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left high_area (by norm_num))
  let y := highB (mass k)*highRate (mass k)
  have hx : y^2 = 1.082^2*0.88^2*√(mass k) := by
    unfold y
    rw [mul_pow,sq (highRate _),← mul_assoc,h.cuts.2.2.2,highRate]
    ring
  have hn : 0 < y := mul_pos ha hc
  change √(mass k)*(3.44*(bell y/y)) ≤ _
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_right (high_tail hy).1 hn.le,
    congrArg (fun x => x*bell y) hx, mul_pos (sqrt_pos.mpr hp) (bell_pos y)]

end
end Halfspace.Two.Test.HighData
