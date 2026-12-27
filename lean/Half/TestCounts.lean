import Half.TestLaw

/-! # Integer formulas for the tie probability, all marked tie moments,
strict-level drift and absolute first moment. -/
namespace Halfspace.Two.Test
open Finset Real
variable {n : ℕ} {B t : ℕ} {w : Fin n → ℕ}

def block (w : Fin n → ℕ) (i : Fin n) : ℤ := w i
def single (i : Fin n) (j : Fin n) : Bool := decide (j = i)

/-- Signed count at the middle digit. P is the ordinary packed law
and Q is the marked product, both natural numbers. -/
def tieCount (B t P Q : ℕ) : ℤ :=
  (digit B t (P+Q) : ℤ) - digit B t P

/-- Strict-level numerator for one coordinate. The unweighted sum of
that coordinate vanishes, so only the middle and lower digits enter. -/
def strictCount (B t P Q : ℕ) : ℤ :=
  -tieCount B t P Q - 2 * ((below B t (P+Q) : ℤ) - below B t P)

lemma block_lin (hw : ∑ i, w i = 2*t) (x : Cube n) :
    lin (vec (block w)) x = 2*((level w x : ℝ)-t) := by
  have he : (∑ i, (w i : ℝ)) = 2*(t : ℝ) := by exact_mod_cast hw
  rw [mul_sub, ← he, level, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> simp [vec, block, sg]; ring

lemma block_zero (hw : ∑ i, w i = 2*t) (x : Cube n) :
    lin (vec (block w)) x = 0 ↔ level w x = t := by
  rw [block_lin hw]
  simp [sub_eq_zero]

lemma prob_eq (hb : 2 * 2^n < B) (hw : ∑ i, w i = 2*t) :
    prob (block w) = (digit B t (pack B w) : ℝ) / 2^n := by
  simp only [prob, ties, Ex, block_zero hw, pack_digit w hb]

lemma ties_eq (hb : 2 * 2^n < B) (hw : ∑ i, w i = 2*t) (m : Fin n → Bool) :
    ties (block w) (chi m) = (tieCount B t (pack B w) (marked B w m) : ℝ) / 2^n := by
  simp only [ties, Ex, block_zero hw, tieCount, Int.cast_sub, Int.cast_natCast,
    marked_digit w m hb]

lemma cond_eq (hb : 2 * 2^n < B) (hw : ∑ i, w i = 2*t) (m : Fin n → Bool) :
    cond (block w) (chi m) = (tieCount B t (pack B w) (marked B w m) : ℝ) /
      digit B t (pack B w) := by
  rw [cond, ties_eq hb hw, prob_eq hb hw, div_div_div_cancel_right₀ (by positivity)]

lemma chi_single (i : Fin n) (x : Cube n) : chi (single i) x = sg (x i) := by
  simp [chi, single]

lemma strict_eq (hb : 2 * 2^n < B-1) (hw : ∑ i, w i = 2*t) (i : Fin n) :
    Ex (fun x => Real.sign (lin (vec (block w)) x) * sg (x i)) =
      (strictCount B t (pack B w) (marked B w (single i)) : ℝ) / 2^n := by
  have h0 : (∑ x : Cube n, sg (x i)) = 0 := by
    have he := Y.Ex_coordinate i
    rw [Ex, div_eq_zero_iff] at he
    exact he.resolve_right (by positivity)
  unfold Ex strictCount tieCount
  push_cast
  rw [marked_digit w _ (by omega), marked_below w _ hb, show ∀ z : ℝ, -z = (∑ x : Cube n, sg (x i)) - z from fun z => by rw [h0, zero_sub],
    mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [chi_single]
  rcases lt_trichotomy (level w x) t with h|h|h
  · have hneg : lin (vec (block w)) x < 0 := by
      rw [block_lin hw]
      exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (by exact_mod_cast h))
    rw [Real.sign_of_neg hneg, ite_eq_right h.ne, ite_eq_left h]
    ring
  · rw [(block_zero hw x).mpr h, ite_eq_left h, ite_eq_right (by omega)]
    simp
  · have hpos : 0 < lin (vec (block w)) x := by
      rw [block_lin hw]
      exact mul_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast h))
    rw [Real.sign_of_pos hpos, ite_eq_right h.ne', ite_eq_right (not_lt_of_ge h.le)]
    ring

lemma drift_eq (hb : 2 * 2^n < B-1) (hw : ∑ i, w i = 2*t) (v : Fin n → ℝ) :
    drift (block w) v =
      (∑ i, v i * (strictCount B t (pack B w) (marked B w (single i)) : ℝ)) / 2^n := by
  simp only [drift, Ex_mul_lin, dot, strict_eq hb hw, mul_div_assoc, sum_div]

lemma mean_eq (hb : 2 * 2^n < B-1) (hw : ∑ i, w i = 2*t) :
    F (vec (block w)) =
      (∑ i, (w i : ℝ) * (strictCount B t (pack B w) (marked B w (single i)) : ℝ)) / 2^n := by
  simpa only [drift, sign_mul_self', F, vec, block, Int.cast_natCast] using
    (drift_eq hb hw (vec (block w)))

end Halfspace.Two.Test
