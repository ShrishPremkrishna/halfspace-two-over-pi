import Half.TestCheck

/-! # A deterministic cubic and sparse prices for the first replay

Only the resulting row comparisons enter the proof. The formulas
choose integer coefficients on the scale T⁴ times the tie count. -/
namespace Halfspace.Two.Test

def fourth (g : Groups) : ℤ := groupSum g fun a => (a:ℤ)^4

def chooseU (g : Groups) (p : Plan) (a b c : ℕ) : ℤ :=
  let d := energy g
  let s := (a:ℤ)^2 + (b:ℤ)^2 + (c:ℤ)^2
  (p.T * count g * 3 * a * b * c * (9*d^2 + 20*d*s - 24 * fourth g)) / (36*d^4)

def chooseV (g : Groups) (p : Plan) (a b : ℕ) : ℤ :=
  let d := energy g
  if b = 0 then 0 else
    ((p.A-6*p.T) * count g * b * (d^2+2*(b:ℤ)^2*d-fourth g)) / (2*d^3) -
    (6 * a * chooseU g p a b b) / b

def chooseS (g : Groups) (p : Plan) (a : ℕ) : ℤ :=
  if a = 0 then 0 else
    -(rest g [a] fun b => b * ((2*p.A-4*p.T)*numerator g [a,b] +
      2*a*chooseV g p a b)) / energy g

def pilot (g : Groups) (p : Plan) : Cubic where
  U := chooseU g p
  V := chooseV g p
  S := chooseS g p
  swap := by intros; unfold chooseU; dsimp only; congr 1; ring
  swap' := by intros; unfold chooseU; dsimp only; congr 1; ring
  U0 := by intros; simp [chooseU]
  V0 := by intros; simp [chooseV]
  S0 := by simp [chooseS]

abbrev Overrides := List (ℕ × ℕ × ℕ)

def price (x : Overrides) (i j : ℕ) : ℕ :=
  match x with
  | [] => 1000
  | (a,b,v)::xs => if a = i && b = j then v else price xs i j

def prices (x : Overrides) : Prices where
  single i := price x (i+1) 0
  pair i j := price x (min i j + 1) (max i j + 1)

structure Case where
  groups : Groups
  plan : Plan
  weights : Overrides

def replay (c : Case) : Bool :=
  check c.groups c.plan (pilot c.groups c.plan) (prices c.weights)

theorem stable_of_replay {n : ℕ} {k : Fin n → ℤ} {batch : List Case} {c : Case}
    (hb : batch.all replay = true) (hc : c ∈ batch)
    (hm : Matches (fun i => (k i).natAbs) c.groups) : Stable k c.plan.r :=
  checked_signed hm (List.all_eq_true.mp hb c hc)

end Halfspace.Two.Test
