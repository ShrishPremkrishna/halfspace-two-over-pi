import Half.TestFast

/-! # Use both orders of a pair at once -/
namespace Halfspace.Two.Test
open Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {p : Plan} {f : Cubic} {a : Prices}

def SymPrices (a : Prices) := ∀ i j, a.pair i j = a.pair j i

lemma sym_prices (x : Overrides) : SymPrices (prices x) := by
  intro i j
  simp only [prices, min_comm, max_comm]

def expense (g : Groups) (p : Plan) (f : Cubic) (a : Prices) (i j k l : ℕ) : ℤ :=
  if k < l then 2 * lastCost g p f a i j k l
  else if k = l then lastCost g p f a i j k l else 0

lemma last_zero (g : Groups) (p : Plan) (f : Cubic) (a : Prices) (i j l : ℕ) :
    lastCost g p f a i j 0 l = 0 := by
  have h0 (x : ℕ) : f.U x 0 l = 0 := by rw [f.swap', f.U0]
  simp [lastCost, distinct, numerator, h0, f.U0]

lemma first_zero (g : Groups) (p : Plan) (f : Cubic) (a : Prices) (j k l : ℕ) :
    lastCost g p f a 0 j k l = 0 := by
  have h0 (x y : ℕ) : f.U 0 x y = 0 := by rw [f.swap, f.swap', f.U0]
  simp [lastCost, distinct, numerator, h0]

private lemma symmetric_last (hw : Matches w g) (hv : Valid w g p) (ha : SymPrices a)
    (f : Cubic) {i j k l : Fin n} (h : i ≠ j) (hk : k ∈ others i j)
    (hl : l ∈ (others i j).erase k) :
    lastCost g p f a (w i) (w j) (w k) (w l) =
      lastCost g p f a (w i) (w j) (w l) (w k) := by
  have he : matrix w g p f i j k l = matrix w g p f i j l k := by
    rw [matrix_swap hw hv, matrix_rev hw hv, matrix_swap hw hv]
  have hik : i ≠ k := by simp [others] at hk; grind
  have hjk : j ≠ k := by simp [others] at hk; grind
  have hil : i ≠ l := by simp [others] at hl; grind
  have hjl : j ≠ l := by simp [others] at hl; grind
  have hlk := (mem_erase.mp hl).1
  simp [matrix, h, hik, hjk, hil, hjl, hlk, hlk.symm] at he
  rw [lastCost, lastCost, he, ha]

private lemma half_sum (s : Finset (Fin n)) (u v : Fin n → Fin n → ℤ)
    (he : ∀ k ∈ s, ∀ l ∈ s.erase k, u k l + u l k = 2 * v k l) :
    (∑ k ∈ s, ∑ l ∈ s.erase k, u k l) = ∑ k ∈ s, ∑ l ∈ s.erase k, v k l := by
  have hs : (∑ k ∈ s, ∑ l ∈ s.erase k, u k l) = ∑ k ∈ s, ∑ l ∈ s.erase k, u l k := by
    have hf (F : Fin n → Fin n → ℤ) : (∑ k ∈ s, ∑ l ∈ s.erase k, F k l) =
        ∑ k ∈ s, ((∑ l ∈ s, F k l) - F k k) := by
      apply sum_congr rfl
      intro k hk
      rw [← sum_erase_add _ _ hk, add_sub_cancel_right]
    rw [hf u, hf (fun k l => u l k), sum_sub_distrib, sum_sub_distrib, sum_comm]
  have hh : (∑ k ∈ s, ∑ l ∈ s.erase k, (u k l + u l k)) =
      ∑ k ∈ s, ∑ l ∈ s.erase k, 2 * v k l :=
    sum_congr rfl fun k hk => sum_congr rfl (he k hk)
  simp only [sum_add_distrib, ← mul_sum] at hh
  linarith

def remainingCost (g : Groups) (p : Plan) (f : Cubic) (a : Prices) (i j k : ℕ) :=
  if i = 0 then (0:ℤ) else reduce3 i j k (expense g p f a i j k) g

lemma expense_eq (hw : Matches w g) (hv : Valid w g p) (ha : SymPrices a)
    (hd : (g.map Prod.fst).Nodup) (f : Cubic) {i j : Fin n} (h : i ≠ j) :
    (∑ k ∈ others i j, remainingCost g p f a (w i) (w j) (w k)) =
      ∑ k ∈ others i j, rest g [w i,w j,w k] (lastCost g p f a (w i) (w j) (w k)) := by
  by_cases hi : w i = 0
  · simp [remainingCost, hi, rest, first_zero, groupSum]
  have h0 (k : ℕ) : expense g p f a (w i) (w j) k 0 = 0 := by simp [expense]
  simp only [remainingCost, ite_eq_right hi,
    reduce3_eq hd (hw.type_mem i) (hw.type_mem j) (hw.type_mem _) (h0 _)]
  have eq (F : ℕ → ℕ → ℤ) (hz : ∀ k, F k 0 = 0) :
      (∑ k ∈ others i j, rest g [w i,w j,w k] (F (w k))) =
        ∑ k ∈ others i j, ∑ l ∈ (others i j).erase k, F (w k) (w l) :=
    sum_congr rfl fun _ hk => rest3 hw h hk (hz _)
  rw [eq _ h0, eq _ (lastCost_zero g p f a (w i) (w j))]
  apply half_sum
  intro k hk l hl
  unfold expense
  rw [← symmetric_last hw hv ha f h hk hl]
  split_ifs <;> omega

end Halfspace.Two.Test
