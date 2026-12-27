import Half.TestRadial

/-! # Recovering coefficients from a single natural number

For the block law, i indexes a sign assignment, s i is its positive
weight and w i is 0, 1 or 2. The ordinary natural number product
at base B encodes the convolution without carries. -/
namespace Halfspace.Two.Test
open Finset
variable {ι : Type*} [Fintype ι] {B : ℕ}

/-- Total weight below t. Reducing a second time modulo B-1 adds
the retained digits. -/
def below (B t p : ℕ) := p % B^t % (B-1)

private lemma low_mod (s w : ι → ℕ) (hw : (∑ i, w i) < B) (t : ℕ) :
    (∑ i, w i * B^(s i)) % B^t =
    ∑ i, if s i < t then w i * B^(s i) else 0 := by
  have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hw
  have he : (∑ i, w i * B^(s i)) ≡
      (∑ i, if s i < t then w i * B^(s i) else 0) [MOD B^t] := by
    apply Nat.ModEq.sum
    intro i _
    split
    · exact Nat.ModEq.refl _
    · rename_i hi
      change _ % _ = 0 % _
      rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
        (Nat.pow_dvd_pow B (le_of_not_gt hi)) (w i)), Nat.zero_mod]
  apply Eq.trans he
  apply Nat.mod_eq_of_lt
  cases t with
  | zero => simp
  | succ t =>
    calc
      _ ≤ ∑ i, w i * B^t := by
        apply sum_le_sum
        intro i _
        split
        · rename_i hi
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (Nat.le_of_lt_succ hi))
        · exact Nat.zero_le _
      _ < B^(t+1) := by
        rw [← sum_mul, pow_succ']
        exact Nat.mul_lt_mul_of_pos_right hw (by positivity)

theorem below_eq (s w : ι → ℕ) (hw : (∑ i, w i) < B-1) (t : ℕ) :
    below B t (∑ i, w i * B^(s i)) = ∑ i, if s i < t then w i else 0 := by
  rw [below, low_mod s w (by omega)]
  have hB : B ≡ 1 [MOD B-1] :=
    Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega : 1 ≤ B)).mpr (dvd_refl _))
  have he : (∑ i, if s i < t then w i * B^(s i) else 0) ≡
      (∑ i, if s i < t then w i else 0) [MOD B-1] := by
    apply Nat.ModEq.sum
    intro i _
    split
    · simpa using (hB.pow (s i)).mul_left (w i)
    · exact Nat.ModEq.refl _
  exact Eq.trans he (Nat.mod_eq_of_lt ((sum_le_sum (fun i _ => by
    split <;> simp : ∀ i ∈ univ, (if s i < t then w i else 0) ≤ w i)).trans_lt hw))

/-- A single digit needs no reduction modulo B-1. -/
def digit (B t p : ℕ) := p / B^t % B

theorem digit_eq (s w : ι → ℕ) (hw : (∑ i, w i) < B) (t : ℕ) :
    digit B t (∑ i, w i * B^(s i)) = ∑ i, if s i = t then w i else 0 := by
  have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hw
  have he : (∑ i, w i * B^(s i)) % B^(t+1) =
      (∑ i, w i * B^(s i)) % B^t + B^t * (∑ i, if s i = t then w i else 0) := by
    rw [low_mod s w hw, low_mod s w hw, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (s i) t with h|h|h
    · simp [h, Nat.lt_succ_of_lt h, h.ne]
    · simp [h, mul_comm]
    · simp [h.ne', not_lt_of_ge h.le, not_lt_of_ge (Nat.succ_le_of_lt h)]
  rw [pow_succ, Nat.mod_mul] at he
  unfold digit
  apply Nat.eq_of_mul_eq_mul_left (show 0 < B^t by positivity)
  exact Nat.add_left_cancel he

end Halfspace.Two.Test
