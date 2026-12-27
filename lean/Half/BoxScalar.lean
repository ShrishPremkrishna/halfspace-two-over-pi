import Half.BoxCheck

/-! # Scalar interface of the middle-band checker

All lengths use 10⁻⁶ unless the checker gives an integer index. Costs and
potential values below use 10⁻⁷. This interface contains no real analysis.
-/
namespace Halfspace.Two.Sel.Middle

/-- Value at an actual time index. Only used for r.start ≤ t ≤ a.last. -/
def V (r : Row) (t k f : Nat) : Nat :=
  (slot r k f >>> (32*(t-140))) % 2^32

/-- Product bound above the common floor on the j-th offset interval. -/
def rect (l p y m j : Nat) : Nat :=
  let idx := (p+y*(j*grid)/(m*A)-A)/100
  mulUp (gauss (l*l+(j*grid)^2)) (gPower idx m) - floorLower

/-- First zero in the next n rectangles starting at j, or j+n. -/
def stopOffset (f : Nat → Nat) : Nat → Nat → Nat
  | 0, j => j
  | n+1, j => if f j == 0 then j else stopOffset f n (j+1)

/-- Weight at the smaller argument of the offset interval, with k an absolute .05 knot. -/
def rectWeight (a : Param) (left : Bool) (k j : Nat) : Nat :=
  weight (if left then k*50000-ceilQ (a.B*(j+1)*grid) A else k*50000+a.b*j*grid/A)

/-- Unnormalized weighted rectangle sum. -/
def scalarRaw (a : Param) (left : Bool) (l p y m k : Nat) : Nat :=
  let f := rect l p y m
  sumN (stopOffset f 212 0) (fun j => f j * rectWeight a left k j)

/-- At an absolute .05 knot the price is rounded up to millionths. -/
def scalarKnot (a : Param) (left : Bool) (l p y m k : Nat) : Nat :=
  let scale := ceilQ (grid <<< 80) (797884*AA)
  (scalarRaw a left l p y m k * scale + (2^80-1)) / 2^80

/-- At an absolute .005 index take the linear interpolant in tenths of a millionth. -/
def scalarPrice (a : Param) (left : Bool) (l p y m t : Nat) : Nat :=
  let knot := scalarKnot a left l p y m
  (10-t%10)*knot (t/10) + t%10*knot (t/10+1)

/-- Numerical edge facts required at every valid source/destination pair. -/
def ScalarEdge (a : Param) (r s : Row) (shift adv need allow : Nat)
    (right left : Nat → Nat) : Prop :=
  0 < shift ∧
  ∀ t f : Nat, r.start ≤ t → t ≤ a.last → f ≤ 5 → (s.r ≤ 750000 → f ≤ adv) →
    let δ := if s.r ≤ 750000 then max shift ((f-1)*projection a 2*a.b/(grid*A)) else shift
    let z := max s.start (t+δ)
    z ≤ a.last →
      right t + left z + V s z need (max f r.waitN-adv) ≤ V r t allow f

/-- The same compatibility rejection as shortOK, followed by a pointwise edge inequality. -/
def ScalarShort (a : Param) (r s : Row) (m y x : Nat) : Prop :=
  let p := (3*m*AA+r.l^2-s.r^2-x^2)/(2*m*A)
  let q := (3*m*AA+s.l^2-r.r^2-x^2)/(2*m*A)
  let total := 3*A-ceilQ (x*x) (m*A)
  let c := A+cap lines r.l x m
  let d := A+cap lines s.l x m
  if p > c || q > d || total > c+d then True else
  let shift := max (a.b*y/A) (y^3/(m*(Nat.sqrt (m*AA)+1)*A)) / grid
  let p := max p (total-d)
  let q := max q (total-c)
  let allow := label ((A : Int)-charge lines r.l p y x m)
  let need := label (charge lines s.l q y x m)
  let adv := min 5 (ceilQ x (projection a 2))
  ScalarEdge a r s shift adv need allow
    (scalarPrice a false r.l p y m) (scalarPrice a true s.l q y m)

/-- Scalar counterpart of stepsOK, with the same fuel. -/
def ScalarSteps (a : Param) (r s : Row) (m low d : Nat) : Nat → Nat → Prop
  | 0, _ => False
  | k+1, x =>
    if x < low then True else
    let y := max low (x-stepSize a m d x)
    ScalarShort a r s m y x ∧ (y = low ∨ ScalarSteps a r s m low d k y)

/-- All short masses and a final mass range with unrestricted half prices. -/
def ScalarMasses (a : Param) (r s : Row) : Nat → Nat → Prop
  | 0, _ => False
  | k+1, m =>
    let p := r.r+s.r
    if m == 8 || gapAt a p m ≥ 800000 then
      let shift := gapAt a p (leastMass a p ((100-m)/2) m) / grid
      ScalarEdge a r s shift 5 0 4
        (scalarPrice a false r.l A 0 2) (scalarPrice a true s.l A 0 2)
    else
      let low := Nat.sqrt (m*AA-p*p)
      let d := projection a m
      ScalarSteps a r s m low d 48 d ∧ ScalarMasses a r s k (m+2)

/-- Row geometry and the exterior and monotonicity requirements of Path.Verified. -/
structure ScalarRow (a : Param) (ceiling : Nat) (r : Row) : Prop where
  lo : 140 ≤ r.start
  hi : r.start ≤ a.last
  radius : r.l < r.r ∧ r.r ≤ L
  delay_eq : r.waitN = delay a r.r
  center : centerOK a r.l r.r (r.start*grid) = true
  first : scalarPrice a true r.l A 0 2 r.start + V r r.start 0 0 ≤ ceiling
  finish : ∀ t k f, r.start ≤ t → t ≤ a.last → k ≤ 4 → f ≤ 5 →
    scalarPrice a false r.l A 0 2 t ≤ V r t k f
  mono : ∀ t k k' f, r.start ≤ t → t ≤ a.last → k ≤ k' → k' ≤ 4 → f ≤ 5 →
    V r t k' f ≤ V r t k f

def Covers (a : Param) (rows : List Row) : Prop :=
  ∀ x y, (x,y) ∈ radCuts.zip radCuts.tail →
    centerOK a (x*1000) (y*1000) ((a.last+1)*grid) = true ∨
      ∃ r ∈ rows, r.l = x*1000 ∧ r.r = y*1000

/-- The assertion about plain integers delivered by a successful packed check. -/
def ScalarBox (d : BoxData) : Prop :=
  validBox d = true ∧
  ∃ (rows : List Row) (ceiling : Nat), budgets d ceiling = true ∧
    Covers (params d) rows ∧
    (∀ r ∈ rows, ScalarRow (params d) ceiling r) ∧
    (∀ r ∈ rows, ∀ s ∈ rows, ScalarMasses (params d) r s 4 2)

end Halfspace.Two.Sel.Middle
