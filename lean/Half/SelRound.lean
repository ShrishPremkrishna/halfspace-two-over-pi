import Half.BoxCheck
import Half.SelOrigin

/-! # Directed integer rounding for the middle boxes -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section

lemma down_le (x y : ℕ) : ((x/y:ℕ):ℝ) ≤ (x:ℝ)/y := by
  by_cases h : y = 0
  · simp [h]
  rw [le_div_iff₀ (by positivity : 0 < (y:ℝ))]
  exact_mod_cast Nat.div_mul_le_self x y

lemma le_up (x y : ℕ) : (x:ℝ)/y ≤ ceilQ x y := by
  by_cases h : y = 0
  · simp [h]
  rw [div_le_iff₀ (by positivity : 0 < (y:ℝ))]
  have hh := Nat.mod_add_div (x+y-1) y
  rw [mul_comm y] at hh
  have h' : x ≤ ceilQ x y*y := by
    unfold ceilQ
    have := Nat.mod_lt (x+y-1) (Nat.pos_of_ne_zero h)
    omega
  exact_mod_cast h'

lemma cast_cut (x y : ℕ) : ((x-y:ℕ):ℝ) = max ((x:ℝ)-y) 0 := by
  rcases le_total y x with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

lemma cut_le (x y : ℕ) {z : ℝ} (hz : 0 ≤ z) (he : (x:ℝ)-y ≤ z) : ((x-y:ℕ):ℝ) ≤ z := by
  rw [cast_cut]; exact max_le he hz

lemma down_lt (x y : ℕ) (hy : 0 < y) : (x:ℝ)/y < ((x/y:ℕ):ℝ)+1 := by
  rw [div_lt_iff₀ (by positivity : 0 < (y:ℝ))]
  have h : x < (x/y+1)*y := (Nat.div_lt_iff_lt_mul hy).mp (by omega)
  exact_mod_cast h

lemma up_lt (x y : ℕ) (hy : 0 < y) : (ceilQ x y:ℝ) < (x:ℝ)/y+1 := by
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity : 0 < (y:ℝ)),sub_mul,one_mul,
    sub_lt_iff_lt_add]
  have h : ceilQ x y*y < x+y := (Nat.div_mul_le_self (x+y-1) y).trans_lt (by omega)
  exact_mod_cast h

lemma down_root (x : ℕ) : (Nat.sqrt x:ℝ)^2 ≤ (x:ℝ) := by rw [pow_two]; exact_mod_cast Nat.sqrt_le x

lemma up_root (x : ℕ) : (x:ℝ) < ((Nat.sqrt x:ℝ)+1)^2 := by
  rw [pow_two]; exact_mod_cast Nat.lt_succ_sqrt x

lemma sumN_cast (n : ℕ) (f : ℕ → ℕ) : (sumN n f:ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Nat.cast_add,ih,sum_range_succ,add_comm]

lemma allN_iff (n : ℕ) (p : ℕ → Bool) : allN n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih => rw [allN,Bool.and_eq_true,ih,Nat.forall_lt_succ_right,and_comm]

lemma kappa_bounds : 0.797884 ≤ kappa ∧ kappa ≤ 0.797885 := by
  unfold kappa
  constructor
  · rw [le_sqrt (by norm_num) (by positivity),le_div_iff₀ pi_pos]
    linarith only [pi_lt_d6]
  · rw [sqrt_le_iff]
    exact ⟨by norm_num, (div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_d6])⟩

lemma pi_bounds : (piL:ℝ)/D ≤ π ∧ π ≤ (piH:ℝ)/D := by
  norm_num [piL,piH,D]
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

end
end Halfspace.Two.Sel.Middle
