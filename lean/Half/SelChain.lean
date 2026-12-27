import Half.SelChecked

/-! # Small finite certificate for separated centers

Keep a lower bound in thousandths on the last scaled center. A new
center starts at the larger of its own minimum and the old bound plus
the certified gap. Charges and budgets are in millionths. -/

namespace Halfspace.Two.Sel

structure Chain where
  count : ℕ
  stop : ℕ
  first : ℕ → ℕ
  gap : ℕ → ℕ → ℕ
  cost : ℕ → ℕ → ℕ

namespace Chain

def next (c : Chain) (i u j : ℕ) :=
  max (c.first j) (if i < c.count then u + c.gap i j else 0)

def verify (c : Chain) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | n+1, i, u, budget =>
    (List.range c.count).all fun j =>
      let v := c.next i u j
      decide (c.stop ≤ v) || (decide (c.cost j v ≤ budget) &&
        verify c n j v (budget-c.cost j v))

open Finset

theorem sound {ι : Type*} {c : Chain} {tag : ι → ℕ} {loc amount : ι → ℝ}
    {n i u budget : ℕ} (ok : c.verify n i u budget = true)
    (S : Finset ι) (ht : ∀ x ∈ S, tag x < c.count)
    (hs : ∀ x ∈ S, loc x < c.stop)
    (h₀ : ∀ x ∈ S, (c.first (tag x) : ℝ) ≤ loc x)
    (hu : ∀ x ∈ S, (c.next i u (tag x):ℝ) ≤ loc x)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (c.gap (tag x) (tag y):ℝ) ≤ |loc y-loc x|)
    (hc : ∀ x ∈ S, ∀ v : ℕ, c.first (tag x) ≤ v → (v:ℝ) ≤ loc x →
      amount x ≤ c.cost (tag x) v) :
    ∑ x ∈ S, amount x ≤ budget := by
  classical
  induction n generalizing S i u budget with
  | zero => simp [verify] at ok
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨x,hx,hmin⟩ := exists_min_image S loc hne
    let v := c.next i u (tag x)
    have hv : (v:ℝ) ≤ loc x := hu x hx
    have hv' : v < c.stop := by exact_mod_cast hv.trans_lt (hs x hx)
    rw [verify, List.all_eq_true] at ok
    have he := ok (tag x) (List.mem_range.mpr (ht x hx))
    change (decide (c.stop ≤ v) || (decide (c.cost (tag x) v ≤ budget) &&
      c.verify n (tag x) v (budget-c.cost (tag x) v))) = true at he
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨hb,hpass⟩ := he.resolve_left hv'.not_ge
    have he' : S.erase x ⊆ S := erase_subset _ _
    have hnext (y : ι) (hy : y ∈ S.erase x) : (c.next (tag x) v (tag y):ℝ) ≤ loc y := by
      have hy' := he' hy
      have hgap := hd x hx y hy' (mem_erase.mp hy).1.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin y hy'))] at hgap
      rw [next, ite_eq_left (ht x hx), Nat.cast_max, Nat.cast_add]
      exact max_le (h₀ y hy') (by linarith)
    have hrest := ih hpass (S.erase x) (fun y h => ht y (he' h)) (fun y h => hs y (he' h))
      (fun y h => h₀ y (he' h)) hnext
      (fun y h z h' => hd y (he' h) z (he' h')) (fun y h => hc y (he' h))
    rw [Nat.cast_sub hb] at hrest
    rw [← add_sum_erase S amount hx]
    have hx' := hc x hx v (le_max_left _ _) hv
    linarith

end Chain
end Halfspace.Two.Sel
