import Half.BoxCheck

/-! Uniform bound at every possible argument of a packed kernel. -/
namespace Halfspace.Two.Sel.Middle.Packed

theorem at_allN {f : Nat → Bool} {n i : Nat} (h : allN n f = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

private def chunk (n : Nat) : Bool :=
  allN 250 fun i => baseWeight (1250+250*n+i) ≤ 23000000000

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem w0 : chunk 0 = true := by decide +kernel
private theorem w1 : chunk 1 = true := by decide +kernel
private theorem w2 : chunk 2 = true := by decide +kernel
private theorem w3 : chunk 3 = true := by decide +kernel
private theorem w4 : chunk 4 = true := by decide +kernel
private theorem w5 : chunk 5 = true := by decide +kernel
private theorem w6 : chunk 6 = true := by decide +kernel
private theorem w7 : chunk 7 = true := by decide +kernel
private theorem w8 : chunk 8 = true := by decide +kernel
private theorem w9 : chunk 9 = true := by decide +kernel
private theorem w10 : chunk 10 = true := by decide +kernel
private theorem w11 : chunk 11 = true := by decide +kernel
private theorem w12 : chunk 12 = true := by decide +kernel
private theorem w13 : chunk 13 = true := by decide +kernel
private theorem w14 : chunk 14 = true := by decide +kernel
private theorem w15 : chunk 15 = true := by decide +kernel
private theorem w16 : chunk 16 = true := by decide +kernel
private theorem w17 : chunk 17 = true := by decide +kernel
private theorem w18 : chunk 18 = true := by decide +kernel
private theorem w19 : chunk 19 = true := by decide +kernel
private theorem w20 : chunk 20 = true := by decide +kernel
private theorem w21 : chunk 21 = true := by decide +kernel
private theorem w22 : chunk 22 = true := by decide +kernel
private theorem w23 : chunk 23 = true := by decide +kernel
private theorem w24 : chunk 24 = true := by decide +kernel
private theorem w25 : chunk 25 = true := by decide +kernel
private theorem w26 : chunk 26 = true := by decide +kernel
private theorem w27 : chunk 27 = true := by decide +kernel
private theorem w28 : chunk 28 = true := by decide +kernel
private theorem w29 : chunk 29 = true := by decide +kernel
private theorem w30 : chunk 30 = true := by decide +kernel
private theorem w31 : chunk 31 = true := by decide +kernel
private theorem w32 : chunk 32 = true := by decide +kernel
private theorem w33 : chunk 33 = true := by decide +kernel
private theorem w34 : chunk 34 = true := by decide +kernel

private theorem checked : allN 35 chunk = true := by
  simp only [allN, Bool.and_eq_true,
    w0, w1, w2, w3, w4, w5, w6,
    w7, w8, w9, w10, w11, w12, w13,
    w14, w15, w16, w17, w18, w19, w20,
    w21, w22, w23, w24, w25, w26, w27,
    w28, w29, w30, w31, w32, w33, w34, and_self]

theorem baseWeight_le {i : Nat} (hi : 1250 ≤ i) : baseWeight i ≤ 23000000000 := by
  by_cases h : i ≥ 10000
  · rw [baseWeight, ite_eq_left h]; exact Nat.zero_le _
  have hc : chunk ((i-1250)/250) = true := at_allN checked (by omega)
  unfold chunk at hc
  have he := at_allN hc (show (i-1250)%250 < 250 by omega)
  rw [show 1250+250*((i-1250)/250)+(i-1250)%250 = i by omega] at he
  exact of_decide_eq_true he

theorem weight_le {u : Nat} (hu : 350000 ≤ u) : weight u ≤ 3000000000 := by
  have h := baseWeight_le (i := u*10000/T) (by unfold T; omega)
  unfold weight ceilQ AA T
  unfold T at h
  omega

end Halfspace.Two.Sel.Middle.Packed
