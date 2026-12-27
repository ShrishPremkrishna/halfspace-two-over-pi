import Half.TestMidMean

/-! # Completing the intermediate drift estimate with the discrete weight gap -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {b R d : ℝ}

private lemma weight_tenth (m : ℤ) (hd : 162 ≤ d) (hs : 16*(m:ℝ)^2 ≤ d) :
    (m:ℝ)^10 ≤ (m:ℝ)^2 + (d/15)^2 * ((m:ℝ)^2*((m:ℝ)^2-1)^2) := by
  by_cases hm : m.natAbs ≤ 1
  · have hh : m = 0 ∨ m = 1 ∨ m = -1 := by omega
    rcases hh with rfl|rfl|rfl <;> norm_num
  have he : 4 ≤ (m:ℝ)^2 := by
    have ht : 2 ≤ |(m:ℝ)| := by
      simpa using (show (2:ℝ) ≤ m.natAbs by exact_mod_cast (show 2 ≤ m.natAbs by omega))
    rw [← sq_abs]; nlinarith only [ht]
  have hf : (m:ℝ)^4 ≤ d/15*((m:ℝ)^2-1) := by
    by_cases hl : m.natAbs ≤ 3
    · have hh : |(m:ℝ)| ≤ 3 := by simpa using (show (m.natAbs:ℝ) ≤ 3 by exact_mod_cast hl)
      have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at hu
      linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ (m:ℝ)^2-1 by linarith),
        mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hu),hu]
    have hh : 4 ≤ |(m:ℝ)| := by
      simpa using (show (4:ℝ) ≤ m.natAbs by exact_mod_cast (show 4 ≤ m.natAbs by omega))
    have hu := pow_le_pow_left₀ (by norm_num) hh 2
    rw [sq_abs] at hu
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ (m:ℝ)^2-1 by linarith),
      mul_le_mul_of_nonneg_right hu (sq_nonneg (m:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf 2)
    (sq_nonneg (m:ℝ)),sq_nonneg (m:ℝ)]

namespace MidData
variable (h : MidData k b R)
include h

lemma tenth_mid :
    √(∑ i, vec k i ^ 10) ≤ √(mass k)+mass k/15*√(sixthError k) := by
  have hp := h.pos
  have hh (i : Fin n) : 16*vec k i ^ 2 ≤ mass k := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2
    rw [sq_abs] at he
    linarith only [he,h.scale]
  have hn : 0 ≤ sixthError k := sum_nonneg fun _ _ => by positivity
  have ht := sum_le_sum (s := univ) fun i _ => weight_tenth (k i) h.large (hh i)
  rw [sum_add_distrib,← mul_sum] at ht
  change (∑ i, vec k i ^ 10) ≤ (∑ i, vec k i ^ 2) + (mass k/15)^2*sixthError k at ht
  rw [← dot_self_eq,← show mass k = dot (vec k) (vec k) from rfl] at ht
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,ht.trans ?_⟩
  rw [add_sq,mul_pow,sq_sqrt hp.le,sq_sqrt hn]
  linarith only [show 0 ≤ 2*√(mass k)*(mass k/15*√(sixthError k)) by positivity]

lemma drift_mid_cost :
    driftCost k 1 (0.9682*√(mass k)) ≤ 0.365*√(sixthError k)/mass k + 0.00024 := by
  have hp := h.pos
  have he : dot (cubicResidual k 1) (cubicResidual k 1) = sixthError k := by
    rw [dot_self_eq,sixthError]
    apply sum_congr rfl
    intro i _
    unfold cubicResidual
    ring
  rw [driftCost,he,mul_pow,show √(mass k)^5 = mass k^2*√(mass k) by
    rw [pow_succ,show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hp.le]]
  have ht : 0.4*√(∑ i, vec k i ^ 10)*√(mass k)/(0.9682^5*(mass k^2*√(mass k))) =
      0.4*√(∑ i, vec k i ^ 10)/(0.9682^5*mass k^2) := by field_simp
  rw [ht]
  have hs : √(mass k) ≤ 0.079*mass k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hp.le]
    linarith only [mul_le_mul_of_nonneg_left h.large hp.le,hp]
  field_simp
  linarith only [h.tenth_mid,hs,mul_le_mul_of_nonneg_left h.large hp.le,hp,
    mul_nonneg hp.le (sqrt_nonneg (sixthError k))]

lemma drift_mid (ho : dot (vec k) v = 0) (hv : dot v v = 1) :
    |normFactor k * drift k v| ≤ 0.365*√(sixthError k)/mass k+0.0006 := by
  have hp := h.pos
  have ha := h.angle.1
  have hu := h.angle.2.2
  have ht : π/4 ≤ π/2 := by linarith [pi_pos]
  have hc (i : Fin n) : (0.9682*√(mass k))^2 ≤ mass k - vec k i^2 := by
    rw [mul_pow,sq_sqrt hp.le]
    have he := pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2
    rw [sq_abs] at he
    linarith only [h.scale,he,hp]
  have h₁ := central_drift hp h.even ho hv ha.le (hu.trans ht)
    (fun i => (h.unit_cut i).trans (by norm_num)) (by positivity) hc 1
  have h₂ := drift_tail h.even hv ha hu ht (by unfold cutRate; positivity : 0 < cutRate (mass k))
    (by linarith only [h.cutoff.1]) h.first_distance
  have ht' : √(mass k)*|∫ t in cutAngle b..π/4, driftIntegrand k v t| ≤ 0.00016 := by
    let y := cutAngle b*cutRate (mass k)
    have hy : 0 < y := by unfold y; linarith only [h.cutoff.1]
    refine (mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _)).trans ?_
    have hx := mul_le_mul_of_nonneg_right h.cutoff.2 (show 0 ≤ bell y/y by have := bell_pos y; positivity)
    change √(mass k)*(bell y/y) ≤ 1.25*y^2*(bell y/y) at hx
    rw [show 1.25*y^2*(bell y/y) = 1.25*(y*bell y) by field_simp] at hx
    have hh : y*bell y ≤ 0.000037 := (tail486 h.cutoff.1).1
    change √(mass k)*(3.44*(bell y/y)) ≤ _
    linarith only [hx,hh]
  have hf := drift_inversion h.even v
  have hi := sub_arc hf.integrable le_rfl (by positivity : 0 ≤ π/4) ht
  apply le_of_mul_le_mul_right _ area_pos
  rw [← hf.normalize k,← abs_of_pos area_pos,← abs_mul,bracket_area hp,abs_mul,
    abs_of_nonneg (sqrt_nonneg _),abs_of_pos area_pos,
    ← integral_add_adjacent_intervals hi (sub_arc hf.integrable (by positivity) ht le_rfl),
    ← integral_add_adjacent_intervals (sub_arc hf.integrable le_rfl ha.le (hu.trans ht))
      (sub_arc hf.integrable ha.le hu ht)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_left
    (abs_add_le _ _) _)) (sqrt_nonneg _)).trans ?_
  linarith only [h₁,ht',h.end_drift hv,mul_le_mul_of_nonneg_right h.drift_mid_cost area_pos.le,one_area]

lemma bounds : MiddleBounds k R (sixthError k) :=
  ⟨h.mean_mid,h.mass_mid,fun _ => h.drift_mid⟩

end MidData
end
end Halfspace.Two.Test
