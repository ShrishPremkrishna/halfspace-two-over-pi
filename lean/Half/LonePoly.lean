import Half.PositivePoly

/-! # Homogenized support comparison for one heavy

Use only nonnegative variables. C/W is the magnitude of the group
coefficient, and u/Z is the fraction of residual energy in the lights.
The weight is Q/7. The numerator and denominator bound 100000√2 R.
Subtract a positive homogeneous term so weak coefficient checks give
a strict comparison even at every endpoint. -/

namespace Halfspace.Two.Lone
open Lean.Grind.CommRing Halfspace.Two.Poly
noncomputable section

def formula {α : Type} [Add α] [Sub α] [Mul α] [Pow α ℕ]
    (lit : ℕ → α) (m Q num den C W u Z : α) : α :=
  let d := m+(lit 4)
  let D := m*(m-(lit 1))*(m-(lit 3))
  let E := ((lit 2)*Q*(m-(lit 2))-(lit 7)*m)*(m-(lit 3))
  let a := (lit 98)*m^2+((lit 6)*Q^2-(lit 441))*m+(lit 294)-(lit 84)*Q-(lit 18)*Q^2
  let g := ((lit 28)*Q-(lit 2)*Q^2)*m^2+((lit 22)*Q^2-(lit 140)*Q-(lit 98))*m-(lit 48)*Q^2
  let j' := (lit 8)*Q*((Q-(lit 7))*m^2+((lit 21)-(lit 7)*Q)*m+(lit 12)*Q)
  let k' := (lit 8)*Q^2*(m-(lit 2))*(m-(lit 3))
  let X := (d*W^2-m*C^2)*u
  let Y := ((lit 7)*(d*W^2-m*C^2)+Q*d*C^2)*Z
  let I := Y*D+E*X
  let J := (Y^2*D+(lit 2)*Y*E*X)*((lit 4)*g*m) + (lit 4)*g*(a*m-g)*X^2 +
    ((lit 4)*g*k'+j'^2)*m*C^2*d*Z*X
  let T := (lit 7)*(num*d*W+(lit 2)*(lit 141422)*C*den)^2 - ((lit 7)-Q)*C^2*d^2*((lit 100000)*den)^2
  I^3*((lit 4)*g*m)*d*((lit 100000)*den)^2 - T*J*D^2*Z

def expression := @formula Expr ⟨Expr.add⟩ ⟨Expr.sub⟩ ⟨Expr.mul⟩ ⟨Expr.pow⟩ Expr.natCast
def gap := formula (α := ℝ) Nat.cast

def box (m Q num den : Expr) (l h : ℕ) : Expr :=
  let s := Expr.var 1
  let t := Expr.var 2
  let u := Expr.var 3
  let v := Expr.var 4
  let C := Expr.add (.mul (.natCast l) s) (.mul (.natCast h) t)
  let W := Expr.mul (.natCast 100) (.add s t)
  Expr.sub (expression m Q num den C W u (.add u v))
    (.mul (.pow (.add s t) 6) (.pow (.add u v) 3))

def tail (l h : ℕ) : Expr :=
  let m := Expr.add (.natCast 12) (.var 0)
  let a := Expr.add (.mul (.natCast 8) m) (.natCast 4)
  let b := Expr.add (.mul (.natCast 2) m) (.natCast 5)
  let c := Expr.add (.mul (.natCast 2) m) (.natCast 9)
  let d := Expr.add (.sub (.mul a b) (.mul (.natCast 8) a)) c
  let num := Expr.mul (.mul (.natCast 100000) d) (.add m (.natCast 2))
  box m (.natCast 4) num (.mul (.mul a b) m) l h

def fixed (m Q R h : ℕ) := box (.natCast m) (.natCast Q)
  (.mul (.natCast 141422) (.natCast R)) (.natCast 1000) 0 h

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem six : check (fixed 6 7 485 61) = true := by decide +kernel
theorem eight : check (fixed 8 4 539 100) = true := by decide +kernel
theorem ten : check (fixed 10 4 573 100) = true := by decide +kernel
theorem box₁ : check (tail 0 50) = true := by decide +kernel
theorem box₂ : check (tail 50 75) = true := by decide +kernel
theorem box₃ : check (tail 75 100) = true := by decide +kernel

theorem eval_expression (f : ℕ → ℝ) (m Q num den C W u Z : Expr) :
    (expression m Q num den C W u Z).denoteF f =
      gap (m.denoteF f) (Q.denoteF f) (num.denoteF f) (den.denoteF f)
        (C.denoteF f) (W.denoteF f) (u.denoteF f) (Z.denoteF f) := by
  rfl

end
end Halfspace.Two.Lone
