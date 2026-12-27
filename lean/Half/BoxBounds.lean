import Half.BoxGuard
import Half.BoxWeight

/-! Range estimates for the fixed-point data before packing. -/
namespace Halfspace.Two.Sel.Middle.Packed

theorem ceil_le {x y k : Nat} (hy : 0 < y) (h : x ≤ k*y) : ceilQ x y ≤ k := by
  rw [ceilQ, Nat.div_le_iff_le_mul hy]
  omega

theorem mulUp_le {x y : Nat} (hx : x ≤ Q) (hy : y ≤ Q) : mulUp x y ≤ Q :=
  ceil_le (by decide) (Nat.mul_le_mul hx hy)

theorem gPower_le (i m : Nat) : gPower i m ≤ Q := by
  have h : gUp i ≤ Q := by
    unfold gUp
    split
    · exact Nat.zero_le _
    · exact min_le_left _ _
  have hz := mulUp_le h h
  unfold gPower
  dsimp only
  split
  · exact hz
  split
  · exact mulUp_le hz hz
  · exact mulUp_le (mulUp_le hz hz) hz

theorem gPower_zero {i : Nat} (hi : 5000 ≤ i) (m : Nat) : gPower i m = 0 := by
  have h : gUp i = 0 := by rw [gUp, ite_eq_left hi]
  have he : mulUp 0 0 = 0 := by decide
  simp [gPower, h, he]

private theorem sqExp_le (n a : Nat) (ha : a ≤ E) : sqExp true n a ≤ E := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    rw [sqExp]
    apply ih
    have h := Nat.mul_le_mul ha ha
    rw [Nat.div_le_iff_le_mul (by decide : 0 < E)]
    simp only [ite_true]
    exact Nat.le_trans (Nat.add_le_add_right h _) (by decide)

private theorem taylor_le (x : Nat) (hx : x ≤ E) :
    (E-x)*(120*E^4) + 60*x^2*E^3 - 20*x^3*E^2 + 5*x^4*E ≤ E*(120*E^4) := by
  have hb : 60*x^2*E^3 ≤ 60*x*E^4 := by
    calc
      _ = 60*x*E^3*x := by ring
      _ ≤ 60*x*E^3*E := Nat.mul_le_mul_left _ hx
      _ = _ := by ring
  have hd : 5*x^4*E ≤ 5*x*E^4 := by
    calc
      _ = 5*x*E*x^3 := by ring
      _ ≤ 5*x*E*E^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
      _ = _ := by ring
  have he : (E-x)*(120*E^4) + 60*x*E^4 + 5*x*E^4 + 55*x*E^4 = E*(120*E^4) := by
    calc
      _ = (E-x+x)*(120*E^4) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hx]
  omega

theorem gauss_le (s : Nat) : gauss s ≤ Q := by
  apply ceil_le (by decide : 0 < E)
  apply Nat.mul_le_mul_left
  unfold expo
  split
  · exact (by decide : 50000 ≤ E)
  · rename_i h
    simp only [ite_true]
    apply sqExp_le
    apply ceil_le (by decide : 0 < 120*E^4)
    apply taylor_le
    omega

theorem rect_le (l p y m j : Nat) : rect l p y m j ≤ Q :=
  Nat.le_trans (Nat.sub_le _ _) (mulUp_le (gauss_le _) (gPower_le _ _))

theorem rectWeight_le {a : Param} (ha : a.B ≤ 330000) (left : Bool) {k j : Nat}
    (hk : 14 ≤ k) (hj : j < 212) : rectWeight a left k j ≤ 3000000000 := by
  apply weight_le
  have he := Nat.mul_le_mul ha (show j+1 ≤ 212 by omega)
  unfold ceilQ grid A
  split <;> omega

end Halfspace.Two.Sel.Middle.Packed
