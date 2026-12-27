import Half.TestHighTest

/-! # Recenter the moment budget at four when few weights are odd -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {R D W s c p e r Q : ℝ}

def defect4 (m : ℤ) := (m:ℝ)^4-4*(m:ℝ)^2+(if m%2 = 1 then (3:ℝ) else 0)

lemma defect4_nonneg (m : ℤ) : 0 ≤ defect4 m := by
  unfold defect4
  by_cases hh : m.natAbs ≤ 1
  · rcases (show m = 0 ∨ m = 1 ∨ m = -1 by omega) with rfl|rfl|rfl <;> norm_num
  have hi : (2:ℝ) ≤ |(m:ℝ)| := by
    simpa using (show (2:ℝ) ≤ m.natAbs by exact_mod_cast (show 2 ≤ m.natAbs by omega))
  have he := pow_le_pow_left₀ (by norm_num) hi 2
  rw [sq_abs] at he
  split <;> linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (m:ℝ))]

lemma defects (k : Fin n → ℤ) :
    ∑ i, defect4 (k i) = (∑ i, vec k i ^ 4)-4*mass k + 3*(odds k:ℝ) := by
  simp only [defect4,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,
    nsmul_eq_mul,mass,dot_self_eq,odds,vec,mul_comm (3:ℝ)]

lemma ratio_sparse (k : Fin n → ℤ) :
    4*mass k-3*(odds k:ℝ) ≤ ∑ i, vec k i ^ 4 := by
  have h := sum_nonneg (s := univ) fun i _ => defect4_nonneg (k i)
  rw [defects] at h
  linarith

structure SparseData (k : Fin n → ℤ) (R D Q : ℝ) : Prop extends HighData k R where
  cutoff : D ≤ mass k
  minD : 308 ≤ D
  few : (odds k:ℝ) ≤ Q

namespace SparseData
variable (h : SparseData k R D Q)
include h

lemma weight_budget (hw : (R-4)*D+3*Q ≤ W*D) :
    ∑ i, defect4 (k i) ≤ W*mass k := by
  have hp : 0 < D := by linarith only [h.minD]
  have hq : 0 ≤ Q := le_trans (Nat.cast_nonneg _) h.few
  rw [defects,h.fourth]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right hw h.pos.le,
    mul_le_mul_of_nonneg_left h.cutoff hq,mul_le_mul_of_nonneg_left h.few hp.le]

lemma cap (hs : 0 ≤ s) (hl : 4 ≤ s*D) (hu : W ≤ s^2*D-4*s)
    (hw : (R-4)*D+3*Q ≤ W*D) (i : Fin n) : vec k i ^ 2 ≤ s*mass k := by
  have hm := (single_le_sum (f := fun j => defect4 (k j))
    (fun _ _ => defect4_nonneg _) (mem_univ i)).trans (h.weight_budget hw)
  have he : vec k i ^ 4 - 4*vec k i ^ 2 ≤ W*mass k := by
    refine le_trans ?_ hm
    unfold defect4 vec; split <;> linarith
  have hp := hl.trans (mul_le_mul_of_nonneg_left h.cutoff hs)
  have hf := hu.trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left h.cutoff (sq_nonneg s)) _)
  by_contra! hn
  linarith only [he,mul_le_mul_of_nonneg_right hf h.pos.le,
    mul_pos (sub_pos.mpr hn) (by linarith only [hp,hn] :
      0 < vec k i ^ 2+s*mass k-4)]

lemma fourth_cost (hs : 0 ≤ s) (hl : 4 ≤ s*D) (hu : W ≤ s^2*D-4*s)
    (hw : (R-4)*D+3*Q ≤ W*D)
    (hv : (s*W)*D^2 + 9*Q ≤ (3*p)^2*D^2) (hp : 0 ≤ p) :
    √(dot (cubicResidual k 4) (cubicResidual k 4)) ≤ 3*p*mass k := by
  have hn := h.pos
  have hb := h.cap hs hl hu hw
  have ht (i) : cubicResidual k 4 i ^ 2 ≤ s*mass k*defect4 (k i)+
      (if k i%2 = 1 then (9:ℝ) else 0) := by
    by_cases hi : (k i).natAbs ≤ 1
    · rcases (show k i = 0 ∨ k i = 1 ∨ k i = -1 by omega) with he|he|he <;>
        norm_num [cubicResidual,defect4,vec,he]
    have hm : (2:ℝ) ≤ |vec k i| := by
      simpa [vec] using (show (2:ℝ) ≤ (k i).natAbs by exact_mod_cast
        (show 2 ≤ (k i).natAbs by omega))
    have he := pow_le_pow_left₀ (by norm_num) hm 2
    rw [sq_abs] at he
    have hd : vec k i ^ 4-4*vec k i ^ 2 ≤ defect4 (k i) := by
      unfold defect4 vec; split <;> linarith
    have hm' := mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (vec k i))
    have hf := mul_nonneg (sub_nonneg.mpr (hb i)) hm'
    unfold cubicResidual
    split <;> linarith only [hf,hm',mul_le_mul_of_nonneg_left hd (mul_nonneg hs hn.le)]
  have hx := sum_le_sum (s := univ) fun i _ => ht i
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hx
  change _ ≤ _ + (odds k:ℝ)*9 at hx
  apply sqrt_le_iff.mpr
  rw [dot_self_eq]
  refine ⟨by positivity,hx.trans ?_⟩
  have hD : 0 < D := by linarith only [h.minD]
  have hq := (Nat.cast_nonneg _).trans h.few
  apply le_of_mul_le_mul_left _ (show 0 < D^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg (mass k)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD.le h.cutoff 2) hq,
    mul_le_mul_of_nonneg_left h.few (sq_nonneg D),
    mul_le_mul_of_nonneg_left (h.weight_budget hw) (show 0 ≤ s*mass k*D^2 by positivity)]

lemma central_cost (hr : R ≤ r) (hs : 0 ≤ s) (hl : 4 ≤ s*D) (hu : W ≤ s^2*D-4*s)
    (hw : (r-4)*D+3*Q ≤ W*D)
    (hv : s*W*D^2 + 9*Q ≤ (3*p)^2*D^2) (hp : 0 ≤ p)
    (hc : 0 < c) (hc' : c^2+s ≤ 1) (he : 0 ≤ e)
    (hx : 0.4^2*s^3*r ≤ (e*c^5)^2)
    (ho : dot (vec k) v = 0) (hd : dot v v = 1) :
    √(mass k)*|∫ t in (0:ℝ)..0.4, driftIntegrand k v t| ≤ (p+e+0.0045)*area := by
  have hn := h.pos
  have hw' : (R-4)*D+3*Q ≤ W*D := by
    linarith only [hw,mul_le_mul_of_nonneg_right hr (by linarith only [h.minD] : 0 ≤ D)]
  have hb := h.cap hs hl hu hw'
  have hc₀ (i) : (c*√(mass k))^2 ≤ mass k - vec k i ^ 2 := by
    rw [mul_pow,sq_sqrt hn.le]
    linarith only [hb i,mul_le_mul_of_nonneg_right hc' hn.le]
  have h₁ := h.fourth_cost hs hl hu hw' hv hp
  have h₂ : ∑ i, vec k i ^ 10 ≤ s^3*r*(mass k)^4 := by
    have ht := tenth_cost k hb
    rw [h.fourth] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hr
      (show 0 ≤ s^3*(mass k)^4 by positivity)]
  have ht : driftCost k 4 (c*√(mass k)) ≤ p+e := by
    unfold driftCost
    apply add_le_add
    · rw [div_le_iff₀ (by positivity)]; linarith only [h₁]
    rw [div_le_iff₀ (by positivity),mul_pow,
      show √(mass k)^5 = (mass k)^2 * √(mass k) by
        rw [pow_succ,show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hn.le]]
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (sum_nonneg fun _ _ => by positivity),mul_pow _ ((mass k)^2)]
    linarith only [h₂,mul_le_mul_of_nonneg_right hx (show 0 ≤ mass k ^ 4 by positivity)]
  have hi := (drift_inversion h.even v).integrable
  have ha := (h.angles.1.trans_le h.angles.2.1).le
  have hπ : (0.4:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  have hu' := h.angles.2.2.trans hπ
  have h₀ := central_drift hn h.even ho hd ha hu' (fun i => (h.limits i).2)
    (by positivity) hc₀ 4
  rw [← integral_add_adjacent_intervals (sub_arc hi le_rfl ha hu')
    (sub_arc hi ha h.angles.2.2 hπ),add_mul (p+e)]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sqrt_nonneg _)).trans
    (by
      rw [mul_add]
      exact add_le_add (h₀.trans (mul_le_mul_of_nonneg_right ht area_pos.le)) (h.central_error hd))

end SparseData
end
end Halfspace.Two.Test
