import Half.TestMidShift

/-! # The three shift bins for intermediate fourth ratios -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {b R H y z : ℝ} {s : ShiftSpec}

private lemma grid_bound {a m : ℤ} (h : upperExp (a^2) ≤ m) :
    bell (micro a) ≤ pico m :=
  (bell_grid a).trans (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))

lemma cost06 : endCost 0.6 ≤ 0.00001 := by
  have h₁ := grid_bound (a := 5400000) (m := 467000) (by decide +kernel)
  have h₂ := grid_bound (a := 6366000) (m := 1600) (by decide +kernel)
  norm_num [endCost,micro,pico] at h₁ h₂ ⊢
  linarith

lemma cost205 : endCost 2.05 ≤ 0.003*area := by
  have h₁ := grid_bound (a := 3950000) (m := 410000000) (by decide +kernel)
  have h₂ := grid_bound (a := 4916000) (m := 5700000) (by decide +kernel)
  have h₃ : 1.25 ≤ area := by
    unfold area
    apply (le_sqrt (by norm_num) (by positivity)).mpr
    linarith only [pi_gt_d4]
  norm_num [endCost,micro,pico] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃]

namespace MidData
variable (h : MidData k b R)
include h

lemma shift_mid (ht : TableEntry s) (hcap : s.cap = false)
    (hw : micro s.W = 0.77) (hm : micro s.V = 0.5)
    (hz : 0 ≤ micro s.z) (hz' : micro s.z ≤ 2.05)
    (hp : PairLimit k (micro s.H)) (ho : dot (vec k) v = 0) (hv : dot v v = 1) :
    shifted k v (micro s.z) * area ≤ micro s.J * area + endCost (micro s.z) := by
  have hs : 12 ≤ √(mass k) :=
    (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.large])
  have hX : 7 ≤ √(mass k)*(π/4) := by nlinarith only [hs,pi_gt_three]
  have h₄ : PriceCap (unitBlock k) 4 (micro s.V) := by
    rw [hm]
    refine ⟨0.25,by norm_num,by norm_num,fun i => (h.unit_small i).trans (by norm_num),?_⟩
    simp only [max_eq_left (sub_nonpos.mpr (h.unit_small _)),Finset.sum_const_zero]
    norm_num
  have hc : ShiftData (unitBlock k) v (micro s.H) (micro s.V) s.cap :=
    ⟨unit_self h.pos,hv,by rw [unitBlock,hat_dot,ho,mul_zero],hp.project h.pos,h₄,
      by simp [hcap]⟩
  obtain ⟨hr⟩ := h.retain_two
  rw [← hw] at hr
  have hf := continuous_window (unitBlock k) v (micro s.z)
  rw [← normalized_shift h.pos h.even,← integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (√(mass k)*(π/4))) (hf.intervalIntegrable _ _)]
  exact add_le_add (ht.partial hX hr hc) (h.end_shift hz hz' hv)

lemma shift_first (ho : dot (vec k) v = 0) (hv : dot v v = 1) :
    shifted k v 0.6 ≤ 0.83651 := by
  have he := h.shift_mid midFirst_entry rfl (by norm_num [micro,midFirst])
    (by norm_num [micro,midFirst]) (by norm_num [micro,midFirst]) (by norm_num [micro,midFirst])
    (by rw [show micro midFirst.H = 0.5 by norm_num [midFirst,micro]]; exact h.pair_half) ho hv
  rw [show micro midFirst.z = 0.6 by norm_num [micro,midFirst],
    show micro midFirst.J = 0.8365 by norm_num [micro,midFirst]] at he
  apply le_of_mul_le_mul_right _ area_pos
  linarith only [he,cost06,one_area]

lemma bin (ht : TableEntry s) (hcap : s.cap = false)
    (hw : micro s.W = 0.77) (hm : micro s.V = 0.5) (hz : micro s.z = 2.05)
    (hH : micro s.H = H) (hp : PairLimit k H)
    (hy : 0.519*y ≤ 1.2-0.83651-0.2*(micro s.J+0.003))
    (hs : (0.710-y)*mass k+0.365*√(sixthError k)+5 < 0.116*((R-1)*mass k)) :
    Stable k 0.70 := by
  refine middle_test h.large h.lo h.hi h.bounds (fun _ => h.shift_first) ?_ hy hs
  intro v ho hv
  have he := h.shift_mid ht hcap hw hm (by rw [hz]; norm_num) hz.le (hH.symm ▸ hp) ho hv
  rw [hz] at he
  apply le_of_mul_le_mul_right _ area_pos
  linarith only [he,cost205]

lemma bin28 (hp : PairLimit k 0.28)
    (hs : 0.062*mass k+0.365*√(sixthError k)+5 < 0.116*((R-1)*mass k)) :
    Stable k 0.70 := by
  apply h.bin (y := 0.648) midShift28_entry rfl _ _ _ _ hp
  all_goals first | linarith only [hs] | norm_num [micro,midShift28]

lemma bin35 (hp : PairLimit k 0.35)
    (hs : 0.068*mass k+0.365*√(sixthError k)+5 < 0.116*((R-1)*mass k)) :
    Stable k 0.70 := by
  apply h.bin (y := 0.642) midShift35_entry rfl _ _ _ _ hp
  all_goals first | linarith only [hs] | norm_num [micro,midShift35]

lemma bin50 (hs : 0.087*mass k+0.365*√(sixthError k)+5 < 0.116*((R-1)*mass k)) :
    Stable k 0.70 := by
  apply h.bin (y := 0.623) midShift50_entry rfl _ _ _ _ h.pair_half
  all_goals first | linarith only [hs] | norm_num [micro,midShift50]

end MidData
end
end Halfspace.Two.Test
