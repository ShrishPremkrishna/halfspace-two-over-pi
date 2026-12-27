import Half.SelSlice

/-! # Positive-denominator fractions for the selection certificates

No normalization is needed. The rectangle contributions are rounded
up once before summation, so denominators do not accumulate. -/

namespace Halfspace.Two.Sel

structure Q where
  num : ℕ
  den : ℕ
  pos : 0 < den

namespace Q

def nat (n : ℕ) : Q := ⟨n,1,by decide⟩
def milli (n : ℕ) : Q := ⟨n,1000,by decide⟩
def micro (n : ℕ) : Q := ⟨n,1000000,by decide⟩
def add (x y : Q) : Q := ⟨x.num*y.den+y.num*x.den,x.den*y.den,Nat.mul_pos x.pos y.pos⟩
def sub (x y : Q) : Q := ⟨x.num*y.den-y.num*x.den,x.den*y.den,Nat.mul_pos x.pos y.pos⟩
def mul (x y : Q) : Q := ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.pos y.pos⟩
def pow (x : Q) (n : ℕ) : Q := ⟨x.num^n,x.den^n,Nat.pow_pos x.pos⟩
def div (x y : Q) : Q :=
  if h : 0 < y.num then ⟨x.num*y.den,x.den*y.num,Nat.mul_pos x.pos h⟩ else nat 0
def le (x y : Q) : Bool := decide (x.num*y.den ≤ y.num*x.den)
def lt (x y : Q) : Bool := decide (x.num*y.den < y.num*x.den)
def minQ (x y : Q) := if x.le y then x else y
def maxQ (x y : Q) := if x.le y then y else x
def up (x : Q) (s : ℕ) := (x.num*s+x.den-1)/x.den

noncomputable def val (x : Q) : ℝ := (x.num:ℝ)/x.den

lemma den_pos (x : Q) : 0 < (x.den:ℝ) := by exact_mod_cast x.pos
lemma nonneg (x : Q) : 0 ≤ x.val := by unfold val; positivity
lemma val_nat (n : ℕ) : (nat n).val = n := by simp [val,nat]
lemma val_milli (n : ℕ) : (milli n).val = n/1000 := by simp [val,milli]
lemma val_micro (n : ℕ) : (micro n).val = n/1000000 := by simp [val,micro]

lemma val_add (x y : Q) : (x.add y).val = x.val + y.val := by
  simp only [val, add, Nat.cast_add, Nat.cast_mul]
  have := x.den_pos
  have := y.den_pos
  field_simp

lemma val_sub (x y : Q) : (x.sub y).val = max (x.val-y.val) 0 := by
  have hx := x.den_pos
  have hy := y.den_pos
  have he : x.val-y.val = (↑(x.num*y.den:ℕ) - ↑(y.num*x.den:ℕ) : ℝ)/(x.den*y.den) := by
    simp only [val, Nat.cast_mul]
    field_simp
  rw [he]
  rcases le_total (y.num*x.den) (x.num*y.den) with h|h
  · rw [max_eq_left (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (by positivity))]
    simp only [sub, val, Nat.cast_sub h, Nat.cast_mul]
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Nat.cast_le.mpr h)) (by positivity))]
    simp [sub, val, Nat.sub_eq_zero_of_le h]

lemma val_mul (x y : Q) : (x.mul y).val = x.val * y.val := by
  simp only [val, mul, Nat.cast_mul, div_mul_div_comm]

lemma val_pow (x : Q) (n : ℕ) : (x.pow n).val = x.val^n := by
  simp only [val, pow, Nat.cast_pow, div_pow]

lemma val_div (x y : Q) : (x.div y).val = x.val / y.val := by
  unfold div
  split
  next h =>
    have := x.den_pos
    have := y.den_pos
    simp only [val, Nat.cast_mul]
    field_simp
  next h => simp [val, nat, show y.num = 0 by omega]

lemma le_iff (x y : Q) : x.le y = true ↔ x.val ≤ y.val := by
  rw [le, decide_eq_true_eq, val, val, div_le_div_iff₀ x.den_pos y.den_pos]
  exact_mod_cast Iff.rfl

lemma lt_iff (x y : Q) : x.lt y = true ↔ x.val < y.val := by
  rw [lt, decide_eq_true_eq, val, val, div_lt_div_iff₀ x.den_pos y.den_pos]
  exact_mod_cast Iff.rfl

lemma val_min (x y : Q) : (x.minQ y).val = min x.val y.val := by
  unfold minQ
  simp only [le_iff]
  split
  next h => exact (min_eq_left h).symm
  next h => exact (min_eq_right (le_of_not_ge h)).symm

lemma val_max (x y : Q) : (x.maxQ y).val = max x.val y.val := by
  unfold maxQ
  simp only [le_iff]
  split
  next h => exact (max_eq_right h).symm
  next h => exact (max_eq_left (le_of_not_ge h)).symm

lemma up_bound (x : Q) {s : ℕ} (hs : 0 < s) : x.val ≤ (x.up s:ℝ)/s := by
  have hh := Nat.mod_lt (x.num*s+x.den-1) x.pos
  have he := Nat.mod_add_div (x.num*s+x.den-1) x.den
  have h : x.num*s ≤ x.up s*x.den := by
    unfold up
    rw [mul_comm _ x.den]
    omega
  rw [val, div_le_div_iff₀ x.den_pos (by positivity)]
  exact_mod_cast h

end Q
end Halfspace.Two.Sel
