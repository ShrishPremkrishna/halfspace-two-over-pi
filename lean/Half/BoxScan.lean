import Half.BoxJoin

/-! Long radial scans in the small-b band. A rejected scan needs just one
failing mass. Accepted scans can be checked in bounded pieces. -/
namespace Halfspace.Two.Sel.Middle.Join

def scanLength (a : Param) (r t : Nat) :=
  min (if a.b < 160000 then 7000 else 400)
    (ceilQ (t^2*AA + r^2*a.b^2) (AA*a.b^2)) / 2 - 1

def scanPart (a : Param) (l r t start n : Nat) :=
  allN n (fun j => centerMass a l r t (2*(start+j)+4))

theorem scan_step {a : Param} {l r t i n : Nat}
    (hl : scanPart a l r t 0 i = true) (hr : scanPart a l r t i n = true) :
    scanPart a l r t 0 (i+n) = true := by
  simp only [scanPart, Nat.zero_add] at *
  induction n with
  | zero => exact hl
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at hr
    rw [← Nat.add_assoc, allN, Bool.and_eq_true]
    exact ⟨hr.1, ih hr.2⟩

theorem scan_ok {a : Param} {l r t n : Nat} (hn : scanLength a r t = n)
    (h : scanPart a l r t 0 n = true) : centerOK a l r t = true := by
  subst n
  simp only [scanPart, Nat.zero_add] at h
  exact h

theorem scan_bad {a : Param} {l r t i : Nat} (hi : i < scanLength a r t)
    (h : centerMass a l r t (2*i+4) = false) : centerOK a l r t = false := by
  change allN (scanLength a r t) (fun j => centerMass a l r t (2*j+4)) = false
  generalize scanLength a r t = n at hi ⊢
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN]
    by_cases he : i = n
    · subst i; rw [h, Bool.false_and]
    · rw [ih (by omega), Bool.and_false]

end Halfspace.Two.Sel.Middle.Join
