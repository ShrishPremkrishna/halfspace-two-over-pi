import Half.TestCounts

/-! # Grouped products for the packed law

A group (i,c) records c coordinates of weight i. Marking one
coordinate changes one plus to a minus in the packed product.
The batch probe forces evaluation of all the distinct-mark entries
of orders one, two and four. -/
namespace Halfspace.Two.Test

abbrev Groups := List (ℕ × ℕ)

def total (g : Groups) : ℕ := (g.map fun p => p.1 * p.2).sum
def size (g : Groups) : ℕ := (g.map Prod.snd).sum
def packed (B : ℕ) (g : Groups) : ℕ := (g.map fun p => (B^p.1+1)^p.2).prod
def markOne (B P i : ℕ) : ℕ := P / (B^i+1) * (B^i-1)

/-- Enumerate subsets up to within-group permutations by splitting on
whether a new coordinate is taken from the leading group. -/
def choices (B : ℕ) (next : Groups → ℕ → List ℕ) (Q : ℕ) : Groups → List ℕ
  | [] => []
  | (i,c)::g =>
    (if c = 0 then [] else next ((i,c-1)::g) (markOne B Q i)) ++
    choices B next Q g

def marks (B : ℕ) : ℕ → Groups → ℕ → List ℕ
  | 0 => fun _ Q => [Q]
  | j+1 => fun g Q => choices B (marks B j) Q g

/-- Sum of squares for benchmarking only. -/
def lawProbe (g : Groups) : ℕ :=
  let B := 2^(size g+2)
  let P := packed B g
  let t := total g/2
  digit B t P +
    ((marks B 1 g P).map fun Q => (strictCount B t P Q).natAbs^2).sum +
    (((marks B 2 g P) ++ (marks B 4 g P)).map fun Q => (tieCount B t P Q).natAbs^2).sum

end Halfspace.Two.Test
