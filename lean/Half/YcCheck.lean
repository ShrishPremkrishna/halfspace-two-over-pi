import Mathlib.Data.Nat.Choose.Basic

/-!
# Integer certificates for the three small balanced slices

A row acts on the successive gaps of a decreasing centered vector, followed by
the retained free coefficient, the remaining norm and the constant 1.
All finite tests in this file use integer operations only.
-/

namespace Halfspace.FlatCert
abbrev Row := Nat → Int
def unit (i : Nat) : Row := fun j => if i = j then 1 else 0
def a (n i : Nat) : Row := fun j =>
  if j+1 < n then (if i ≤ j then (n : Int) else 0) - (j+1 : Nat) else 0

def total (n : Nat) (f : Nat → Int) : Int :=
  ((List.range n).map f).sum

def Q (n i j : Nat) : Int :=
  (n : Int) * n * (unit (n+1) i * unit (n+1) j - unit (n-1) i * unit (n-1) j -
      unit n i * unit n j) - total n (fun k => a n k i * a n k j)

abbrev Rows := List (List Int)
abbrev Terms := List (Nat × Nat × Nat)
def entry (u : Rows) (l : Nat) : Row := fun j => (u.getD l []).getD j 0
def cross (u : Rows) (p : Nat × Nat × Nat) (i j : Nat) : Int :=
  (p.2.2 : Int) * (entry u p.1 i * entry u p.2.1 j + entry u p.1 j * entry u p.2.1 i)

def gap (n C : Nat) (u : Rows) (ps : Terms) (i j : Nat) : Int :=
  (C : Int) * Q n i j - (ps.map (fun p => cross u p i j)).sum

def check (n C : Nat) (u : Rows) (ps : Terms) : Bool :=
  (List.range (n+2)).all fun i => (List.range (n+2)).all fun j =>
    decide (j < i) || decide (0 < gap n C u ps i j)

/-- At a leaf the base-three digit indexed by the Boolean mask selects one of
the three lower bounds. Only branches with exactly k further ones contribute. -/
def choices (n code j : Nat) : Nat → Nat → Nat → Int → Int
  | 0, k, m, s =>
    if k = 0 then
      let d := code / 3^m % 3
      if d = 0 then 10000*s else if d = 1 then -10000*s else 7071*(n : Int)*unit n j
    else 0
  | l+1, k, m, s =>
    if k > l+1 then 0 else
    (if k = 0 then 0 else choices n code j l (k-1) (2*m+1) (s + a n (n-(l+1)) j)) +
      choices n code j l k (2*m) (s - a n (n-(l+1)) j)

def row (n M count code : Nat) : Row := fun j =>
  (n : Int)*M*count*unit (n+1) j - 10*choices n code j n (n/2) 0 ((n : Int)*unit (n-1) j)

/-- In order, orientation, residual norm, upper and lower pairs, mixed pair,
and a single free coefficient. The last bound is unused at ten. -/
def linear (n A H R : Nat) : List Row :=
  [fun j => a n 0 j + a n (n-1) j,
   fun j => (R : Int)*unit (n+1) j - 1000*unit n j,
   fun j => (n : Int)*A*unit (n+1) j - 1000*a n 0 j - 1000*a n 1 j,
   fun j => (n : Int)*A*unit (n+1) j + 1000*a n (n-1) j + 1000*a n (n-2) j,
   fun j => (n : Int)*H*unit (n+1) j - 1000*a n 0 j - 1000*n*unit (n-1) j] ++
  (if n < 10 then [fun j => 721*unit (n+1) j - 1000*unit (n-1) j] else [])

def expected (n M A H R : Nat) (codes : List Nat) : List Row :=
  (List.range (n+2)).map unit ++ linear n A H R ++ codes.map (row n M (n.choose (n/2)))

def matchesRows (n : Nat) : Rows → List Row → Bool
  | [], [] => true
  | r :: u, f :: fs =>
    ((List.range (n+2)).all fun j => decide (r.getD j 0 = f j)) && matchesRows n u fs
  | _, _ => false

/-- The nonnegative product weights include the positive scalings of both rows.
The checker makes no assumption about how the weights were found. -/
structure Certificate (n M A H R : Nat) where
  codes : List Nat
  u : Rows
  ps : Terms
  C : Nat
  pos : 0 < C
  rows : matchesRows n u (expected n M A H R codes) = true
  matrix : check n C u ps = true

end Halfspace.FlatCert
