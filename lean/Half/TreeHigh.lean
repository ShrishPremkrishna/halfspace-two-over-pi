import Half.TreeHighReplay

/-! # Selection above maximum coordinate 0.55 -/
namespace Halfspace.Two

theorem high_upperContacts {n : ℕ} (a : Fin n → ℝ) (ha : dot a a = 1)
    (hh : ∃ i, 0.55 ≤ |a i|) (hu : ∀ i, |a i| ≤ 0.80) :
    Selects upperContacts a :=
  Trees.HighRoot.selects Trees.high_checked ha hh hu

end Halfspace.Two
