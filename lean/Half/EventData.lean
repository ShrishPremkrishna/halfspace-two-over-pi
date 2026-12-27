import Half.EventPoint
import Half.EventGroup

/-! # Rational tests for individual cells -/
namespace Halfspace.Two.Event
open Real Finset G
variable {i j k q : ℕ}

structure Plan where
  u : ℚ
  v : ℚ
  w : ℚ
  r : ℚ
  D : ℚ
  Y : ℚ
  t : ℚ
  g : ℚ

def fits (n : ℕ) (u r : ℚ) : Bool :=
  decide ((n*u = 2*((n/2 : ℕ):ℚ)-n ∨ n*u = n-2*((n/2 : ℕ):ℚ)) ∧
    (n ≤ 1 ∨ (|n*u| ≤ n ∧ 4*r*((n:ℚ)-1)^2 ≤ (n-|n*u|)^2)))

namespace Plan
variable (p : Plan)

def L (i j k : ℕ) := p.u*(i*p.u) + p.v*(j*p.v) + p.w*(k*p.w)

def valid (i j k : ℕ) : Bool :=
  let B := p.L i j k ^ 2 / 2 - p.r * p.L i j k
  fits i p.u p.r && fits j p.v p.r && fits k p.w p.r &&
  decide (0 < p.t ∧ p.t*p.g ≤ 1 ∧ 0 ≤ p.r ∧ 2*p.r ≤ 1 ∧
    i*p.u+2*(j*p.v)+3*(k*p.w) = 0 ∧ p.Y^2 ≤ p.r ∧ p.D^2 ≤ B ∧
    (p.Y*p.D)^2 ≤ (p.r-p.Y^2)*(B-p.D^2))

def main (i j k : ℕ) (x y z : ℚ) : Bool :=
  decide ((x = i*p.u ∧ y = j*p.v ∧ z = k*p.w) ∨
    (x = -(i*p.u) ∧ y = -(j*p.v) ∧ z = -(k*p.w)))

def proj (x y z : ℚ) := p.u*x + p.v*y + p.w*z

def Q (i j k : ℕ) (x y z : ℚ) : ℚ :=
  let m := p.proj x y z / p.L i j k
  let a := x/i-m*p.u
  let b := y/j-m*p.v
  let c := z/k-m*p.w
  a*(i*a) + b*(j*b) + c*(k*c)

structure Line where
  A : ℚ
  B : ℚ
  C : ℚ

noncomputable def Line.atReal (l : Line) (c : ℝ) := (l.A:ℝ)+l.B*c+l.C*|c|

def charge (H Q t g : ℚ) : ℚ :=
  if 49*(Q+(1/t*H)^2) ≤ 100*H^2 then 1/t else g

def price (i j k : ℕ) (x y z : ℚ) : Line :=
  let H := x+2*y+3*z
  let F := p.proj x y z
  let R := p.Q i j k x y z
  let g := charge H R p.t p.g
  if p.main i j k x y z then ⟨p.t*p.Y,0,p.t*p.D⟩
  else if H ≠ 0 ∧ 49*(R+(g*H)^2) ≤ 100*H^2 then
    ⟨(2*(p.t*g)-1)*|H|,p.t*(if H < 0 then -1 else 1)*F,0⟩
  else ⟨-|H|,0,-p.t*|F|⟩

noncomputable def S (i j k q : ℕ) := grp i j k q p.u p.v p.w

lemma normS : dot (p.S i j k q) (p.S i j k q) = p.L i j k := by
  rw [S,grp_dot,L]; push_cast; rfl

end Plan

lemma fits_total {a r : ℚ} (h : fits i a r = true) :
    ∃ x : Cube i, total x = (i:ℝ)*a := by
  obtain ⟨x,hx⟩ := total_exists (Nat.div_le_self i 2)
  rcases (of_decide_eq_true h).1 with h|h
  · exact ⟨x,hx.trans (by exact_mod_cast h.symm)⟩
  · refine ⟨neg x,?_⟩
    rw [show total (neg x) = -total x from lin_neg _ _,hx,neg_sub]
    exact_mod_cast h.symm

lemma fits_rate {a r : ℚ} {s : ℝ} (h : fits i a r = true) (hs : |s| = |(i:ℝ)*a|) :
    Rate i s r := by
  unfold Rate
  rw [hs]
  exact_mod_cast (of_decide_eq_true h).2

end Halfspace.Two.Event
