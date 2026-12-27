import Half.BoxJoin

/-! Keep evaluation of lengths and endpoints separate from summation. -/
namespace Halfspace.Two.Sel.Middle.Join

theorem credit_fixed {N h H b B i j u v c : Nat}
    (hi : 3*N = i) (hj : 2800-first H b B = j)
    (ho : sumN i (originF N h b B) = u)
    (hw : sumN j (weakF H b B) = v)
    (hc : decide (fromSums N b u v > c*100) = true) :
    decide (credit N h H b B > c*100) = true := by
  subst i j
  exact credit_step ho hw hc

theorem pay_fixed {d : BoxData} {k h H b B c N : Nat}
    (hn : budgetN d = N)
    (hh : d.hlo = h) (hH : d.hhi = H) (hb : d.blo+budgetStep d*k = b) (hB : min (b+budgetStep d) d.bhi = B)
    (hp : decide (credit N h H b B > c*100) = true) :
    (let z := d.blo+budgetStep d*k
     decide (credit (budgetN d) d.hlo d.hhi z (min (z+budgetStep d) d.bhi) > c*100)) = true := by
  subst N h H b B
  exact hp

end Halfspace.Two.Sel.Middle.Join
