import Half.TestPacking

/-! # The packed law for marked signs

For each marked coordinate, replace the factor B^k + 1 by B^k - 1.
Adding this product to the ordinary one gives nonnegative coefficients
twice the counts with positive character. This avoids signed digit
extraction and works for arbitrary sets of marks. -/
namespace Halfspace.Two.Test
open Finset
variable {n : ℕ} {B t : ℕ}

def pack (B : ℕ) (w : Fin n → ℕ) := ∏ i, (B ^ w i + 1)

def marked (B : ℕ) (w : Fin n → ℕ) (m : Fin n → Bool) :=
  ∏ i, if m i then B ^ w i - 1 else B ^ w i + 1

def level (w : Fin n → ℕ) (x : Cube n) := ∑ i, if x i then w i else 0

def chi (m : Fin n → Bool) (x : Cube n) : ℝ :=
  ∏ i, if m i then sg (x i) else 1

lemma pack_sum (w : Fin n → ℕ) :
    pack B w = ∑ x : Cube n, B ^ level w x := by
  let f (i : Fin n) (b : Bool) := B ^ (if b then w i else 0)
  have he := Fintype.prod_sum (κ := fun _ : Fin n => Bool) f
  simpa [pack, level, f, ← prod_pow_eq_pow_sum, Fintype.sum_bool] using he

lemma marked_sum (w : Fin n → ℕ) (m : Fin n → Bool) (hb : 0 < B) :
    (marked B w m : ℝ) = ∑ x : Cube n, chi m x * (B : ℝ) ^ level w x := by
  let f (i : Fin n) (b : Bool) : ℝ :=
    (if m i then sg b else 1) * (B : ℝ) ^ (if b then w i else 0)
  have he := Fintype.prod_sum (κ := fun _ : Fin n => Bool) f
  have h (i : Fin n) : (↑(if m i then B ^ w i - 1 else B ^ w i + 1 : ℕ) : ℝ) =
      ∑ b : Bool, f i b := by
    have hp : 1 ≤ B ^ w i := Nat.one_le_pow _ _ hb
    cases hh : m i <;> simp [f, hh, sg, Nat.cast_sub hp, sub_eq_add_neg]
  unfold marked
  rw [Nat.cast_prod, prod_congr rfl (fun i _ => h i), he]
  simp only [f, prod_mul_distrib, chi, level, prod_pow_eq_pow_sum]

noncomputable section

private def twice (m : Fin n → Bool) (x : Cube n) : ℕ :=
  if chi m x = 1 then 2 else 0

private lemma twice_cast (m : Fin n → Bool) (x : Cube n) :
    (twice m x : ℝ) = 1 + chi m x := by
  have e : chi m x ^ 2 = 1 := by
    rw [chi, ← prod_pow]
    exact prod_eq_one fun i _ => by split <;> simp [sg_sq]
  unfold twice
  have hs : chi m x = 1 ∨ chi m x = -1 := by
    have hz : (chi m x - 1) * (chi m x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h|h
    · left; linarith
    · right; linarith
  rcases hs with h|h <;> norm_num [h]

private lemma twice_sum (w : Fin n → ℕ) (m : Fin n → Bool) (hb : 0 < B) :
    pack B w + marked B w m = ∑ x : Cube n, twice m x * B ^ level w x := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add, marked_sum w m hb, pack_sum]
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, twice_cast, add_mul, one_mul,
    sum_add_distrib]

private lemma small (m : Fin n → Bool) (hb : 2 * 2^n < B) :
    (∑ x : Cube n, twice m x) < B := by
  calc
    _ ≤ ∑ _x : Cube n, 2 := sum_le_sum fun x _ => by unfold twice; split <;> decide
    _ < B := by simpa [Cube, Fintype.card_fun, mul_comm] using hb

private lemma ones (hb : 2 * 2^n < B) : (∑ _x : Cube n, 1 : ℕ) < B := by
  simp [Cube]
  omega

lemma pack_digit (w : Fin n → ℕ) (hb : 2 * 2^n < B) (t : ℕ) :
    (digit B t (pack B w) : ℝ) =
      ∑ x : Cube n, if level w x = t then (1 : ℝ) else 0 := by
  have he := digit_eq (level w) _ (ones hb) t
  simp only [one_mul] at he
  rw [pack_sum, he]
  push_cast
  rfl

lemma marked_digit (w : Fin n → ℕ) (m : Fin n → Bool) (hb : 2 * 2^n < B) (t : ℕ) :
    (digit B t (pack B w + marked B w m) : ℝ) - digit B t (pack B w) =
      ∑ x : Cube n, if level w x = t then chi m x else 0 := by
  rw [twice_sum w m (by omega), digit_eq _ _ (small m hb), pack_digit w hb,
    Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> simp [twice_cast]

lemma marked_below (w : Fin n → ℕ) (m : Fin n → Bool) (hb : 2 * 2^n < B-1) (t : ℕ) :
    (below B t (pack B w + marked B w m) : ℝ) - below B t (pack B w) =
      ∑ x : Cube n, if level w x < t then chi m x else 0 := by
  have he := below_eq (level w) _ (ones hb) t
  simp only [one_mul] at he
  rw [twice_sum w m (by omega), below_eq _ _ (small m hb), pack_sum, he,
    Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> simp [twice_cast]

end
end Halfspace.Two.Test
