import Half.TreeReplay

/-! # Selection for concentrated vectors -/
namespace Halfspace.Two

theorem concentrated_upperContacts {n : ℕ} (a : Fin n → ℝ) (ha : dot a a = 1)
    (hb : (0.33 : ℝ)^2 ≤ ∑ i, a i ^ 4) (hu : ∀ i, |a i| ≤ 0.80) :
    Selects upperContacts a :=
  Trees.Root.selects Trees.root_checked ha hb hu

end Halfspace.Two
