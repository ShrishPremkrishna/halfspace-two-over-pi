import Half.TreeCheck

/-! # Join two literal subtrees without reducing either child's box in elaboration -/
namespace Halfspace.Two.Trees

def linkOK (xs : Box) (t i v : ℕ) (l : Box) (u : ℕ) (r : Box) (w : ℕ) : Bool :=
  decide (i ≤ xs.length ∧ leftBox xs i v = l ∧ min t v = u ∧ rightBox xs t i v = r ∧ t = w)

theorem link {cut : Bool} {xs : Box} {t : ℕ} (i v : ℕ)
    {l : Box} {u : ℕ} {r : Box} {w : ℕ}
    (hl : Safe l u cut) (hr : Safe r w cut) (h : linkOK xs t i v l u r w = true) :
    Safe xs t cut := by
  rw [linkOK,decide_eq_true_eq] at h
  exact join_safe i v h.1 (by rw [h.2.1,h.2.2.1]; exact hl)
    (by rw [h.2.2.2.1,h.2.2.2.2]; exact hr)

end Halfspace.Two.Trees
