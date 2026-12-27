import Half.TestHighArea
import Half.TestHighTables

/-! # Two- and four-coordinate prices and the full shifted integral -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {R J H z L : ℝ} {s : ShiftSpec}

namespace HighData
variable (h : HighData k R)
include h

lemma high_budget (hj : 0 < J) (hh : 0.2 ≤ H)
    (hr : R-1 ≤ J*(308*(H/2)^4-(H/2)^2)) :
    ∃ q, Budget k J (H/2*√(mass k)) q := by
  have hn := h.pos
  apply tangent_budget
  · linarith only [mul_le_mul hh h.root (by norm_num) (by linarith)]
  rw [h.fourth,mul_pow,mul_pow,sq_sqrt hn.le,
    show √(mass k)^4 = mass k^2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hn.le]]
  linarith only [mul_le_mul_of_nonneg_right hr hn.le,mul_le_mul_of_nonneg_right h.large
    (show 0 ≤ J*(H/2)^4*mass k by positivity)]

lemma retain_three :
    Nonempty (Retained (unitBlock k) 0.73 (√(mass k)*0.4)) := by
  have hp := h.pos
  let S := univ.filter fun i => |vec k i| ≤ 3
  have he (i : Fin n) : baseline 16 (vec k i) ≤
      if |vec k i| ≤ 3 then vec k i ^ 2 else 0 := by
    split
    · exact baseline_le (k i) (by norm_num)
    next hi =>
      apply baseline_zero (k i) (by norm_num)
      by_contra! hn
      have hh := within_nat (m := k i) (j := 4) (by norm_num; exact hn)
      exact hi (by simpa [vec] using (show ((k i).natAbs:ℝ) ≤ 3 by
        exact_mod_cast (show (k i).natAbs ≤ 3 by omega)))
  have hu (i : Fin n) : unitBlock k i ^ 2 = vec k i ^ 2 / mass k := by
    rw [← sq_abs,unit_abs,div_pow,sq_abs,sq_sqrt hp.le]
  refine ⟨S,?_,?_⟩
  · simp only [hu,← sum_div]
    rw [le_div_iff₀ hp]
    have hs := sum_le_sum (s := univ) fun i _ => he i
    rw [← sum_filter] at hs
    refine le_trans ?_ hs
    simp only [baseline,← sum_div,sum_sub_distrib,← mul_sum,← dot_self_eq]
    have hr := h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi hp.le)
    unfold mass at *
    linarith only [hr,hp]
  intro i hi
  rw [unit_abs,mul_comm _ 0.4,mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne']
  linarith only [(mem_filter.mp hi).2,pi_gt_three]

omit h in
private lemma high_window_symm (b v : Fin n → ℝ) (z t : ℝ) :
    window b v z t = (phi (t • b + z • v)+phi (t • b + z • (-v)))/2 := by
  have hneg (u : Fin n → ℝ) : phi (-u) = phi u := by simp [phi]
  unfold window wave
  rw [neg_smul,show -(t • b)+z • v = -(t • b+z • (-v)) by rw [smul_neg]; abel,hneg]

lemma outside_window (hz : 0 ≤ z) (hz' : z ≤ 1.3) (hv : dot v v = 1) :
    Outside k z 1 (fun t => window (unitBlock k) v z (√(mass k)*t)) := by
  intro t _ u hu _ hd
  have hx : (√(mass k)*t) • unitBlock k = t • vec k := by
    change _ • ((√(mass k))⁻¹ • vec k) = _
    rw [smul_smul,mul_comm _ t,mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr h.pos).ne',mul_one]
  have he (w : Fin n → ℝ) (hw : dot w w = 1) :
      phi (t • vec k + z • w) ≤ bell (u-z) := by
    have hn : 0 ≤ distanceSq (t • vec k) := dot_self_nonneg _
    refine (le_abs_self _).trans ((shift_gaussian _ hw hz).trans
      (bell_anti (by linarith) (le_max_of_le_right ?_)))
    exact sub_le_sub_right ((le_sqrt (by linarith) hn).mpr hd) _
  dsimp only
  rw [high_window_symm,hx,one_mul]
  linarith only [he v hv,he (-v) (by simpa [dot] using hv)]

lemma inner_shift (ht : TableEntry s) (hcap : s.cap = false)
    (hw : micro s.W = 0.73)
    (hh : 0.2 ≤ micro s.H) (hm : 0.2 ≤ micro s.V)
    (h₂ : R-1 ≤ 2*(308*(micro s.H/2)^4-(micro s.H/2)^2))
    (h₄ : R-1 ≤ 4*(308*(micro s.V/2)^4-(micro s.V/2)^2))
    (ho : dot (vec k) v = 0) (hv : dot v v = 1) :
    (∫ t in (0:ℝ)..√(mass k)*0.4, window (unitBlock k) v (micro s.z) t) ≤ micro s.J*area := by
  obtain ⟨_,hp⟩ := h.high_budget (by norm_num : (0:ℝ) < 2) hh h₂
  obtain ⟨_,hq⟩ := h.high_budget (by norm_num : (0:ℝ) < 4) hm h₄
  have hp' : PairLimit k (micro s.H) := fun i j hij => (hp.two hij).trans_eq (by ring)
  have hc : ShiftData (unitBlock k) v (micro s.H) (micro s.V) s.cap :=
    ⟨unit_self h.pos,hv,by rw [unitBlock,hat_dot,ho,mul_zero],hp'.project h.pos,
      hq.price h.pos (by norm_num) (by norm_num) (by linarith),by simp [hcap]⟩
  obtain ⟨hr⟩ := h.retain_three
  rw [← hw] at hr
  have hX : 7 ≤ √(mass k)*0.4 := by linarith only [h.root]
  exact ht.partial hX hr hc

lemma shift (ht : TableEntry s) (hcap : s.cap = false)
    (hw : micro s.W = 0.73) (hz : 0 ≤ micro s.z) (hz' : micro s.z ≤ 1.3)
    (hh : 0.2 ≤ micro s.H) (hm : 0.2 ≤ micro s.V)
    (h₂ : R-1 ≤ 2*(308*(micro s.H/2)^4-(micro s.H/2)^2))
    (h₄ : R-1 ≤ 4*(308*(micro s.V/2)^4-(micro s.V/2)^2))
    (ha : ArcPrice k (micro s.z) L) (ho : dot (vec k) v = 0) (hv : dot v v = 1) :
    shifted k v (micro s.z) ≤ micro s.J+L := by
  let f := window (unitBlock k) v (micro s.z)
  have hf : Continuous f := continuous_window _ _ _
  have hg : Continuous fun t => f (√(mass k)*t) := by fun_prop
  have he := ha zero_le_one (hg.intervalIntegrable _ _) (h.outside_window hz hz' hv)
  rw [integral_comp_mul_left f (sqrt_pos.mpr h.pos).ne',smul_eq_mul,
    mul_inv_cancel_left₀ (sqrt_pos.mpr h.pos).ne',one_mul] at he
  apply le_of_mul_le_mul_right _ area_pos
  rw [← normalized_shift h.pos h.even,← integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (√(mass k)*0.4)) (hf.intervalIntegrable _ _),add_mul]
  exact add_le_add (h.inner_shift ht hcap hw hh hm h₂ h₄ ho hv) he

end HighData
end
end Halfspace.Two.Test
