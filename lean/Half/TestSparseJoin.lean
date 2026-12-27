import Half.TestSparsePhysical

/-! # The three sparse endpoint costs, before division by the Gaussian area -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {s : SparseSpec} {b J A B Z : ℤ}
    {R C L E z d : ℝ} {f : ℝ → ℝ} {v : Fin n → ℝ}

structure EndPrice (k : Fin n → ℤ) (z J A B : ℝ) : Prop where
  wave : ∀ v, dot v v = 1 → backArea k (edgeWave k v z) 0 4.5 ≤ J
  mean : ∀ d, 0 ≤ d → d ≤ 2 → backArea k (fun t => -combined k d t) 0 4.5 ≤ A
  drift : ∀ v, dot v v = 1 → backArea k (fun t => -driftIntegrand k v t) 0 4.5 ≤ B

lemma end_price (hd : 308 ≤ mass k) (he : EvenForm k) (h : Nonempty (s.Selection k))
    (ha : 0 ≤ micro s.a) (hc : 0 ≤ micro s.c) (hj : s.j ≤ 9)
    (hb : 1.04 ≤ micro b*√(mass k)) (hz : 0 ≤ Z)
    (hp : PairPrice s b A B) (hw : Bands s Z 0 (Z+1) J) :
    EndPrice k (micro Z) (micro J) (micro A) (micro B) := by
  obtain ⟨p⟩ := h
  refine ⟨fun v hv => hw.full p hd hz hv,?_,?_⟩
  · intro d hlo hhi
    have hi : PairInput p b d (unitBlock k) :=
      ⟨hd,he,unit_self (by linarith),hlo,hhi,ha,hc,hj,hb⟩
    exact (hp hi).1
  intro v hv
  have hi : PairInput p b 0 v := ⟨hd,he,hv,le_rfl,by norm_num,ha,hc,hj,hb⟩
  exact (hp hi).2

lemma Physical.plus (h : Physical k L) (hd : 308 ≤ mass k)
    (hi : IntervalIntegrable f MeasureTheory.volume 0 (π/2))
    (hc : 0 ≤ C) (hf : Outside k 1.1 C f) (he : 0 ≤ E) (hm : backArea k f 0 4.5 ≤ E) :
    √(mass k)*(∫ t in (0.4:ℝ)..π/2, f t) ≤ (C*L+0.8*E)*area := by
  have hu : back k 4.5 ≤ π/2 := (back_anti _ (by norm_num : (0:ℝ) ≤ 4.5)).trans_eq (back_base _)
  have hh : 0.4 ≤ back k 4.5 := by linarith only [back_floor hd]
  rw [← integral_add_adjacent_intervals (sub_arc hi (by norm_num) hh hu)
    (sub_arc hi (by linarith only [hh]) hu le_rfl),mul_add,add_mul]
  rw [backArea,back_base] at hm
  exact add_le_add (h hc hi hf) (by linarith only [hm,mul_le_mul_of_nonneg_left high_area he])

lemma HighData.edge_outside (h : HighData k R) (hz : 0 ≤ z) (hz' : z ≤ 1.1)
    (hv : dot v v = 1) : Outside k 1.1 1 (edgeWave k v z) := by
  intro t ht u hu hh he
  refine (h.outside_window hz (by linarith) hv t ht u hu hh he).trans ?_
  exact mul_le_mul_of_nonneg_left (bell_anti (by linarith) (by linarith)) zero_le_one

def InsideShift (k : Fin n → ℤ) (z I : ℝ) : Prop :=
  ∀ v, dot (vec k) v = 0 → dot v v = 1 →
    (∫ t in (0:ℝ)..√(mass k)*0.4, window (unitBlock k) v z t) ≤ I*area

lemma HighData.inside11 (h : HighData k R) : InsideShift k 1.1 0.5535 := by
  intro v ho hv
  rw [← show micro highLast.z = 1.1 by norm_num [micro,highLast],
    ← show micro highLast.J = 0.5535 by norm_num [micro,highLast]]
  apply h.inner_shift highLast_entry rfl _ _ _ _ _ ho hv
  all_goals norm_num [micro,highLast]
  all_goals linarith only [h.hi]

namespace HighData
variable {I F M H : ℝ} (h : HighData k R)
include h

lemma sparse_shift (hz : 0 ≤ z) (hz' : z ≤ 1.1) (he : 0 ≤ E)
    (hi : InsideShift k z I) (hp : Physical k L) (hm : EndPrice k z E M H)
    (ho : dot (vec k) v = 0) (hv : dot v v = 1) :
    shifted k v z ≤ I+(L+0.8*E) := by
  have hx := hp.plus h.large ((edge_cont _ _ _).intervalIntegrable _ _) zero_le_one
    (h.edge_outside hz hz' hv) he (hm.wave v hv)
  unfold edgeWave at hx
  let g := window (unitBlock k) v z
  have hg : Continuous g := continuous_window _ _ _
  rw [integral_comp_mul_left g (sqrt_pos.mpr h.pos).ne',smul_eq_mul,
    mul_inv_cancel_left₀ (sqrt_pos.mpr h.pos).ne',one_mul] at hx
  apply le_of_mul_le_mul_right _ area_pos
  rw [← normalized_shift h.pos h.even,← integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 (√(mass k)*0.4)) (hg.intervalIntegrable _ _),add_mul]
  exact add_le_add (hi v ho hv) hx

lemma sparse_drift (hp : Physical k L)
    (hv : dot v v = 1) (hh : 0 ≤ H)
    (hm : backArea k (fun t => -driftIntegrand k v t) 0 4.5 ≤ H)
    (hd : √(mass k)*|∫ t in (0:ℝ)..0.4, driftIntegrand k v t| ≤ F*area) :
    -(F+(0.26*L+0.8*H)) ≤ bracket k (driftIntegrand k v) := by
  have hi := (drift_inversion h.even v).integrable
  have hu : (0.4:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  have he := hp.plus h.large hi.neg (by norm_num : (0:ℝ) ≤ 0.26)
    (outside_drift k hv le_rfl (by norm_num)) hh hm
  simp only [Pi.neg_apply,integral_neg] at he
  apply le_of_mul_le_mul_right _ area_pos
  rw [bracket_area h.pos,← integral_add_adjacent_intervals
    (sub_arc hi le_rfl (by norm_num) hu) (sub_arc hi (by norm_num) hu le_rfl)]
  have hx := (mul_le_mul_of_nonneg_left (neg_le_abs _) (sqrt_nonneg _)).trans hd
  linarith only [he,hx]

lemma sparse_mean {G : ℝ} (hp : Physical k L) (hc : 0 ≤ d) (ht : d ≤ 2)
    (he : 0 ≤ M) (hm : backArea k (fun t => -combined k d t) 0 4.5 ≤ M)
    (hg : G*area ≤ √(mass k)*(∫ t in (0:ℝ)..0.4, combined k d t)) :
    G-(0.054*L+0.8*M) ≤ bracket k (combined k d) := by
  have hi := combined_integrable (k := k) (by linarith only [h.large]) h.even d
  have hu : (0.4:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  have hx := hp.plus h.large hi.neg (by norm_num : (0:ℝ) ≤ 0.054)
    (outside_gain k hc ht le_rfl (by norm_num)) he hm
  simp only [Pi.neg_apply,integral_neg] at hx
  apply le_of_mul_le_mul_right _ area_pos
  rw [bracket_area h.pos,← integral_add_adjacent_intervals
    (sub_arc hi le_rfl (by norm_num) hu) (sub_arc hi (by norm_num) hu le_rfl)]
  linarith only [hx,hg]

end HighData
end
end Halfspace.Two.Test
