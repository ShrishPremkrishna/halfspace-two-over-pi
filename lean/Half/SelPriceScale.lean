import Half.SelKnot

/-! # From weighted rectangle sums to the checker price -/

namespace Halfspace.Two.Sel.Middle
open Finset
noncomputable section

lemma scale_round (R : ℕ) :
    (R:ℝ)/Q^2/200 ≤ kappa *
      ((ceilQ (R*ceilQ (grid <<< 80) (797884*AA)) (2^80):ℝ)/A) := by
  have hA := apos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right kappa_bounds.1 (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_up _ _) hA.le) (by norm_num : (0:ℝ) ≤ 0.797884))
  rw [Nat.cast_mul R]
  have h := mul_le_mul_of_nonneg_left (le_up (grid <<< 80) (797884*AA))
    (Nat.cast_nonneg (α := ℝ) R)
  norm_num only [Nat.shiftLeft_eq,grid,AA,A,Q,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h ⊢
  linarith only [h]

lemma scale_knot (p : Param) (left : Bool) (l q y m k : ℕ) :
    (scalarRaw p left l q y m k:ℝ)/Q^2/200 ≤ kappa * ((scalarKnot p left l q y m k:ℝ)/A) := by
  have h := scale_round (scalarRaw p left l q y m k)
  rw [show ∀ a : ℕ, ceilQ a (2^80) = (a+(2^80-1))/2^80 from
    fun a => by unfold ceilQ; rw [Nat.add_sub_assoc (by decide)]] at h
  exact h

def contribution (p : Param) (left : Bool) (l q y m t i : ℕ) :=
  (loFrac t*((rectWeight p left (t/10) i:ℝ)/Q) +
    hiFrac t*((rectWeight p left (t/10+1) i:ℝ)/Q)) * ((rect l q y m i:ℝ)/Q)

lemma price_sum (p : Param) (left : Bool) (l q y m t : ℕ) :
    (∑ i ∈ range (stopOffset (rect l q y m) 212 0), contribution p left l q y m t i)/200 ≤
      kappa * money (scalarPrice p left l q y m t) := by
  let K := scalarKnot p left l q y m
  have hu : 0 ≤ loFrac t := by unfold loFrac; positivity
  have hv : 0 ≤ hiFrac t := by unfold hiFrac; positivity
  have h₁ := mul_le_mul_of_nonneg_left (scale_knot p left l q y m (t/10)) hu
  have h₂ := mul_le_mul_of_nonneg_left (scale_knot p left l q y m (t/10+1)) hv
  refine le_trans (le_of_eq ?_) ((add_le_add h₁ h₂).trans_eq ?_)
  · simp only [scalarRaw,sumN_cast,Nat.cast_mul,sum_div,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold contribution
    ring
  · change loFrac t * (kappa * ((K (t/10):ℝ)/A)) +
      hiFrac t * (kappa * ((K (t/10+1):ℝ)/A)) =
        kappa * money ((10-t%10)*K (t/10) + t%10*K (t/10+1))
    rw [loFrac,hiFrac,money,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,A,Nat.cast_ofNat]
    ring

end
end Halfspace.Two.Sel.Middle
