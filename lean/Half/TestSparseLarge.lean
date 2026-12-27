import Half.TestSparseTest

/-! # The tighter central estimates at mass 600

The same fourth-root cuts now start beyond 4.70 Gaussian units.
Keep the actual ratio in the mass term.
-/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R d a c y r : ℝ}

lemma sparse_large_tail (hy : 4.70 ≤ y) :
    y*bell y ≤ 0.000076 ∧ bell y/y ≤ 0.0000035 := by
  have he : bell 4.70 ≤ 0.000016 := by
    have hu : upperExp ((4700000:ℤ)^2) ≤ 16000000 := by decide +kernel
    have hh := (bell_grid 4700000).trans
      (show pico (upperExp ((4700000:ℤ)^2)) ≤ pico 16000000 from
        div_le_div_of_nonneg_right (by exact_mod_cast hu) (by norm_num))
    norm_num [micro,pico] at hh ⊢
    exact hh
  constructor
  · exact (bell_weight_anti (by norm_num) hy).trans (by linarith)
  rw [div_le_iff₀ (by linarith)]
  linarith only [hy,he,bell_anti (by norm_num) hy]

lemma large_factor (hd : 600 ≤ d) (ha : 4.70 ≤ √d*a) (hl : R ≤ 8) :
    12*0.0825*area ≤ secondFactor d a - 15*((R-1)*d)/(24*d^2)*area := by
  have hp : 0 < d := by linarith
  have h₁ : 0.251/d ≤ 0.00042 := by rw [div_le_iff₀ hp]; linarith
  have h₂ : 1/d ≤ 0.00167 := by rw [div_le_iff₀ hp]; linarith
  have h₃ : 15*((R-1)*d)/(24*d^2) ≤ 0.00730 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hl hp.le,mul_le_mul_of_nonneg_left hd hp.le,hp]
  have h₄ := mul_le_mul (show 0.99958 ≤ 1-0.251/d by linarith)
    (show 0.99833 ≤ 1-1/d by linarith) (by norm_num) (by linarith)
  unfold secondFactor
  rw [add_mul,one_div (√d*a),← div_eq_inv_mul]
  linarith only [(sparse_large_tail ha).1,(sparse_large_tail ha).2,high_area,
    mul_le_mul_of_nonneg_right h₃ area_pos.le,mul_le_mul_of_nonneg_right h₄ area_pos.le]

lemma large_sin_cost (ha : 0 < a) (hu : a ≤ 0.4) (hc : 0 < c)
    (hy : 4.70 ≤ a*c) (hx : 0.919 ≤ a^2*c) (hr : √d ≤ 1.137*c) :
    √d*(bell (a*c)/(a*c*c)/sin a^2) ≤ 0.00009*area := by
  have hs : 0.973*a ≤ sin a := by
    linarith only [sin_ge_sub_cube ha.le,ha,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu 2) ha.le]
  have hn : 0 < sin a := by linarith
  have h₁ : 0.89 ≤ (a*c)*sin a := by
    linarith only [hx,mul_le_mul_of_nonneg_left hs (show 0 ≤ a*c by positivity)]
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_left h₂ (bell_pos (a*c)).le
  have h₄ := mul_le_mul_of_nonneg_right (sparse_large_tail hy).1 (show 0 ≤ a*c*sin a^2 by positivity)
  refine (mul_le_mul_of_nonneg_right hr (by have := bell_pos (a*c); positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left high_area (by norm_num))
  field_simp
  rw [mul_comm c a]
  linarith only [h₃,h₄,mul_nonneg (mul_nonneg ha.le hc.le) (sq_nonneg (sin a))]

namespace HighData
variable (h : HighData k R) (hd₆ : 600 ≤ mass k)
include h hd₆

lemma large_cuts :
    4.70 ≤ √(mass k)*highA (mass k) ∧ 4.70 ≤ highB (mass k)*highRate (mass k) := by
  have hp := h.pos
  have ht : 24.49 ≤ √(mass k) :=
    (le_sqrt (by norm_num) h.pos.le).mpr (by linarith)
  have hu : 4.948 ≤ √(√(mass k)) :=
    (le_sqrt (by norm_num) (sqrt_nonneg _)).mpr (by linarith)
  have hx := sq_sqrt (sqrt_nonneg (mass k))
  unfold highA highB highRate
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hx,hu,mul_le_mul_of_nonneg_right hu (sqrt_nonneg (√(mass k)))]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hx,hu,mul_le_mul_of_nonneg_right hu (sqrt_nonneg (√(mass k)))]

lemma large_gain :
    0.0825*(R-1)*area ≤ √(mass k)*(∫ t in (0:ℝ)..highA (mass k), gainIntegrand k t) := by
  have hp := h.pos
  have hn := sub_nonneg.mpr h.lo
  have hg := central_gain (k := k) (by linarith only [h.large]) h.even h.angles.1
    (by linarith only [h.angles.2.1,h.angles.2.2]) (fun i => (h.limits i).1)
    (mul_nonneg hn hp.le) (by rw [h.fourth]; linarith)
  rw [show (R-1)*mass k/(12*mass k) = (R-1)/12 by field_simp] at hg
  refine le_trans ?_ hg
  linarith only [mul_le_mul_of_nonneg_left (large_factor hd₆ (h.large_cuts hd₆).1 h.hi) hn]

lemma large_mass :
    (1-R/1200-0.000003)*area ≤
      √(mass k)*(∫ t in (0:ℝ)..highA (mass k), phi (t • vec k)) := by
  have hp := h.pos
  have hr : 0 ≤ R := by linarith only [h.lo]
  have he := central_mass hp h.angles.1 (fun i => (h.limits i).1)
    (show 0 ≤ R/600 by positivity) (by
      rw [h.fourth]
      linarith only [mul_le_mul_of_nonneg_right hd₆ (mul_nonneg hr hp.le)])
  exact le_trans (by linarith only [(sparse_large_tail (h.large_cuts hd₆).1).2,high_area]) he

lemma large_inner (hr : 0 ≤ r) :
    (0.0825*(R-1)+r*(1-R/1200-0.000003))*area ≤
      √(mass k)*(∫ t in (0:ℝ)..highA (mass k), combined k r t) := by
  have hi := sub_arc (gain_inversion h.even (by linarith only [h.large])).integrable
    le_rfl h.angles.1.le (by linarith only [h.angles.2.1,h.angles.2.2,pi_gt_three])
  unfold combined
  rw [integral_add hi (((continuous_phi (vec k)).intervalIntegrable _ _).const_mul r),
    integral_const_mul]
  linarith only [h.large_gain hd₆,mul_le_mul_of_nonneg_left (h.large_mass hd₆) hr]

lemma large_mean (hr : 0 ≤ r) (hr' : r ≤ 2) :
    (0.0825*(R-1)+r*(1-R/1200-0.000003)-0.00018)*area ≤
      √(mass k)*(∫ t in (0:ℝ)..0.4, combined k r t) := by
  have hp := h.pos
  have hd : 1 < mass k := by linarith only [h.large]
  have hu : (0.4:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  obtain ⟨ha,hab,hb⟩ := h.angles
  have hbp := ha.trans_le hab
  obtain ⟨hx,hy⟩ := h.large_cuts hd₆
  obtain ⟨hx',hy'⟩ := h.cuts.2.2
  rw [mul_comm] at hx
  have hc : 0 < highRate (mass k) := by unfold highRate; positivity
  have hm := mass_loss_tail hd h.even ha hab (hb.trans hu) hr hr'
    (sqrt_pos.mpr hp) h.first_gaussian
  have hn := mass_loss_tail hd h.even hbp hb hu hr hr' hc fun t ht =>
    (distance_bound _).trans (exp_le_exp.mpr (by linarith only [h.central_distance t ht]))
  have h₁ := large_sin_cost (d := mass k) ha (hab.trans hb) (sqrt_pos.mpr hp) hx
    (by linarith only [hx']) (by linarith only [sqrt_nonneg (mass k)])
  have h₂ := large_sin_cost (d := mass k) hbp hb hc hy (by linarith only [hy'])
    (by unfold highRate; linarith only [sqrt_nonneg (mass k)])
  have hi := combined_integrable hd h.even r
  rw [← integral_add_adjacent_intervals (sub_arc hi le_rfl hbp.le (hb.trans hu))
    (sub_arc hi hbp.le hb hu),← integral_add_adjacent_intervals
      (sub_arc hi le_rfl ha.le (hab.trans (hb.trans hu))) (sub_arc hi ha.le hab (hb.trans hu))]
  linarith only [h.large_inner hd₆ hr,h₁,h₂,mul_le_mul_of_nonneg_left hm (sqrt_nonneg (mass k)),
    mul_le_mul_of_nonneg_left hn (sqrt_nonneg (mass k))]

end HighData
end
end Halfspace.Two.Test
