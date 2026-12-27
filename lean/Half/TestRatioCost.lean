import Half.TestLowBounds
import Half.TestMergeBudget

/-! # The cubic and tenth moment errors down to energy 400 -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b l s c e r u : ℝ}

namespace LowData
variable (h : LowData k b l)
include h

lemma cap_sq (hu : 1 ≤ s*mass k) (hl : l ≤ s^2*mass k-s) :
    b^2 ≤ s*mass k := by
  by_contra! hn
  have ht : 0 < b^2 + s*mass k - 1 := by linarith only [hu,hn]
  linarith only [h.excess,mul_le_mul_of_nonneg_right hl h.pos.le,
    mul_pos (sub_pos.mpr hn) ht]

lemma tenth_refined : ∑ i, vec k i ^ 10 ≤ mass k + 1.125*(b^2)^3*(l*mass k) := by
  have hb : 9 ≤ b^2 := by nlinarith only [h.three]
  have he : 1 + b^2 + (b^2)^2 + (b^2)^3 ≤ 1.125*(b^2)^3 := by
    linarith only [hb,mul_le_mul_of_nonneg_left hb (sq_nonneg b),
      mul_le_mul_of_nonneg_left hb (sq_nonneg (b^2))]
  have hi (i : Fin n) : vec k i ^ 10 ≤ vec k i ^ 2 +
      1.125*(b^2)^3*(vec k i ^ 4-vec k i ^ 2) := by
    have hs : vec k i ^ 2 ≤ b^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2
    have hf : 1+vec k i^2 + (vec k i^2)^2 + (vec k i^2)^3 ≤ 1.125*(b^2)^3 :=
      le_trans (by gcongr) he
    linarith only [mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr
      (show vec k i ^ 2 ≤ vec k i ^ 4 from int_sq_gap (k i)))]
  refine (sum_le_sum (s := univ) fun i _ => hi i).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,h.fourth,← dot_self_eq]
  unfold mass
  ring

lemma cubic_linear :
    √(dot (cubicResidual k (1+l)) (cubicResidual k (1+l))) ≤ (l/3)*mass k := by
  have hp := h.pos
  have hn := h.nonneg
  have hb : 9 ≤ b^2 := by nlinarith only [h.three]
  have hs : 9*(b^2-1) ≤ l*mass k := by
    linarith only [h.excess,mul_le_mul_of_nonneg_right hb (show 0 ≤ b^2-1 by linarith)]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,(projection_cost k (b := b^2) (fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2) h.fourth).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hn hp.le),
    mul_nonneg (sq_nonneg l) hp.le]

lemma cubic_tangent (hc : 0 < c) :
    √(dot (cubicResidual k (1+l)) (cubicResidual k (1+l))) ≤
      (3*c*l/4+1/(1600*c^3))*mass k := by
  let t := (b^2-1)/mass k
  have hp := h.pos
  have hn := h.nonneg
  have hb : 9 ≤ b^2 := by nlinarith only [h.three]
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  have he : (b^2-1)^2 ≤ l*mass k := by linarith only [h.excess,hb]
  have hw : 400*t^2 ≤ l := by
    unfold t
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.large (sq_nonneg (b^2-1)),
      mul_le_mul_of_nonneg_right he hp.le]
  have hx : 2*c*t ≤ c^3*l + 1/(400*c) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (400*c^2*t-1),mul_le_mul_of_nonneg_left hw (show 0 ≤ c^4 by positivity)]
  have hy : t ≤ c^2*l/2 + 1/(800*c^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*c by positivity)
    refine hx.trans_eq ?_
    field_simp; ring
  have hz : l*t ≤ (3*c*l/4 + 1/(1600*c^3))^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*c^2 by positivity)
    have hh : 4*c^2*(3*c*l/4+1/(1600*c^3))^2 = (c^2*l+(c^2*l/2+1/(800*c^2)))^2 := by
      field_simp; ring
    rw [hh]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_le_add_right hy (c^2*l)) 2)
    linarith only [sq_nonneg (c^2*l-t)]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,(projection_cost k (b := b^2) (fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2) h.fourth).trans ?_⟩
  have hh : t*mass k = b^2-1 := div_mul_cancel₀ _ hp.ne'
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
  linarith only [congrArg (fun x => l*x*mass k) hh,mul_nonneg (sq_nonneg l) hp.le]

lemma ratio_cost (hs : b^2 ≤ s*mass k) (hs' : 0 ≤ s) (hl : l ≤ r)
    (hc : 0 < c) (he : 0 ≤ e)
    (hh : 0.4^2*(1/400^3+1.125*s^3*r) ≤ (e*c^5)^2)
    (hu : √(dot (cubicResidual k (1+l)) (cubicResidual k (1+l))) ≤ u*mass k) :
    driftCost k (1+l) (c*√(mass k)) ≤ u/3+e := by
  have hp := h.pos
  have hn := h.nonneg
  have hf : mass k ≤ 1/400^3 * (mass k)^4 := by
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) h.large 3) hp.le]
  have ht : ∑ i, vec k i ^ 10 ≤ (1/400^3 + 1.125*s^3*r) * (mass k)^4 := by
    have hm := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hs 3)
      (mul_le_mul_of_nonneg_right hl hp.le) (by positivity) (by positivity)
    linarith only [h.tenth_refined,hf,hm]
  unfold driftCost
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hu]
  rw [div_le_iff₀ (by positivity),mul_pow,
    show √(mass k)^5 = (mass k)^2 * √(mass k) by
      rw [pow_succ,show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hp.le]]
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (sum_nonneg fun _ _ => by positivity),mul_pow _ ((mass k)^2)]
  linarith only [ht,mul_le_mul_of_nonneg_right hh (show 0 ≤ mass k ^ 4 by positivity)]

end LowData
end
end Halfspace.Two.Test
