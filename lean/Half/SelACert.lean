import Half.SelChain

/-! # The six radius groups and their gap and sum certificates -/

namespace Halfspace.Two.Sel.RegionA
open Real Q

def topR : ℕ → ℕ
  | 0 => 692
  | 1 => 710
  | 2 => 815
  | 3 => 900
  | 4 => 1050
  | _ => 1245

def first : ℕ → ℕ
  | 0 => 2513
  | 1 => 969
  | 2 => 959
  | 3 => 950
  | 4 => 931
  | _ => 902

def coeff : ℕ → ℕ
  | 0 => 3450
  | 1 => 24450
  | 2 => 22600
  | 3 => 19000
  | 4 => 12000
  | _ => 7000

def frac (p : ℕ) := micro (500000 + Nat.sqrt (250000000000-40000*p^2))
def sep (p : ℕ) := Nat.sqrt ((frac p).num^3/1000000000000)

def testGap (p v : ℕ) :=
  let q := frac p
  half.le q && q.le (nat 1) &&
    ((((milli 200).pow 2).mul ((milli p).pow 2)).add (q.pow 2)).le q &&
    ((milli v).pow 2).le (q.pow 3)

def gap (i j : ℕ) := sep (topR i+topR j)
def ranges := List.range 6

theorem gaps : (ranges.all fun i =>
    decide (0 < first i) && (decide (i = 0) || testGap (topR i) (first i)) &&
    ranges.all fun j => testGap (topR i+topR j) (gap i j)) = true := by decide +kernel

def charge (i v : ℕ) := if i = 0 then coeff i else
  ((micro (coeff i)).div ((milli v).pow 2)).up 1000000

def program : Chain := ⟨6,3000,first,gap,charge⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem certificate : program.verify 7 6 0 37000 = true := by decide +kernel

lemma gap_info {i : ℕ} (hi : i < 6) :
    (0 < first i ∧ (i = 0 ∨ testGap (topR i) (first i) = true)) ∧
    ∀ j < 6, testGap (topR i+topR j) (gap i j) = true := by
  have h := List.all_eq_true.mp gaps i (List.mem_range.mpr hi)
  simpa only [ranges, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true,List.mem_range] using h

lemma gap_ok {p v : ℕ} (h : testGap p v = true) :
    1/2 ≤ (frac p).val ∧ (frac p).val ≤ 1 ∧
    0.20^2*(milli p).val^2 ≤ (frac p).val*(1-(frac p).val) ∧
    (milli v).val^2 ≤ (frac p).val^3 := by
  simp only [testGap, Bool.and_eq_true, Q.le_iff, val_pow, val_mul, val_add, val_half,
    val_nat, Nat.cast_one, show (milli 200).val = 0.20 by norm_num [val_milli]] at h
  exact ⟨h.1.1.1,h.1.1.2,by linarith [h.1.2],h.2⟩

lemma charge_le {i v : ℕ} {u : ℝ} (hi : i < 6) (hv : first i ≤ v) (hu : v ≤ 1000*u) :
    (micro (coeff i)).val / multiplier (decide (i ≠ 0)) u ≤ (micro (charge i v)).val := by
  by_cases h : i = 0
  · simp [h, multiplier, charge]
  have hp := (gap_info hi).1.1.trans_le hv
  have hh : (milli v).val ≤ u := by rw [val_milli]; linarith
  have hn : 0 < (milli v).val := by rw [val_milli]; positivity
  simp only [multiplier, ne_eq, h, not_false_eq_true, decide_true, ite_true, charge, ite_false]
  refine le_trans (div_le_div_of_nonneg_left (Q.nonneg _) (sq_pos_of_pos hn)
    (pow_le_pow_left₀ hn.le hh 2)) ?_
  rw [← val_pow, ← val_div, val_micro (Q.up _ _)]
  have hh' := Q.up_bound ((micro (coeff i)).div ((milli v).pow 2)) (by decide : 0 < 1000000)
  push_cast at hh'
  exact hh'

end Halfspace.Two.Sel.RegionA
