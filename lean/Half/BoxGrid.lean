import Half.BoxJoin

/-! The left table depends only on the upper endpoint, and the right table
only on the lower endpoint, with the same final time in each case. -/
namespace Halfspace.Two.Sel.Middle.Join

theorem left_eq {a b : Param} (h : a.B = b.B) (hl : a.last = b.last) :
    basis a true = basis b true := by
  have he : kernelWord a true = kernelWord b true := by
    funext j
    simp only [kernelWord, knots, h, hl, ite_true]
  simp only [basis, he]

theorem right_eq {a b : Param} (h : a.b = b.b) (hl : a.last = b.last) :
    basis a false = basis b false := by
  have he : kernelWord a false = kernelWord b false := by
    funext j
    simp only [kernelWord, knots, h, hl, Bool.false_eq_true, ↓reduceIte]
  simp only [basis, he]

end Halfspace.Two.Sel.Middle.Join
