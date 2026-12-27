import Init

/-!
A natural-number checker for SelectMiddle.md. The intended soundness theorem:
for sorted nonnegative unit a, h₀ ≤ max a ≤ H and b₀ ≤ sqrt (beta a) ≤ B,
check box = true implies Halfspace.Two.Sel.Selects upperContacts a.
This file implements the computation. The bridge to the real estimates is separate.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Halfspace.Two.Sel.Middle

structure Pot where
  start : Nat
  values : List Nat
deriving Inhabited

structure BoxData where
  hlo : Nat
  hhi : Nat
  blo : Nat
  bhi : Nat
  pots : List Pot

def A : Nat := 1000000
def AA : Nat := 1000000000000
def Q : Nat := 1000000000
def E : Nat := 10000000000000000000000
def D : Nat := 10000000000000000000
def piL : Nat := 31415926535897932384
def piH : Nat := 31415926535897932385
def cL : Nat := 4934802
def cH : Nat := 4934803
def L : Nat := 1060000
def T : Nat := 2800000
def grid : Nat := 5000
def ceilQ (x y : Nat) : Nat := (x + y - 1) / y
def mulUp (x y : Nat) : Nat := ceilQ (x*y) Q
def sq (x : Nat) : Nat := x*x
def pow4 (x : Nat) : Nat := sq (sq x)
def clip (x l h : Nat) : Nat := min h (max l x)
def absDiff (x y : Nat) : Nat := (x-y)+(y-x)
def allN : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allN n f
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f n + sumN n f

-- Taylor at reduced angle; the absolute error in sine is at most 10000/D.
def sineHor (x : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => sineHor x k (D - a*x/(D*D*(2*k+2)*(2*k+3)))

-- sin(π i/10000) on the nonnegative half turn, in units D.
def sine (i : Nat) : Nat :=
  let x := min i (10000-i)*piL/10000
  x*sineHor (x*x) 13 D/D

-- Upper bound for Q*w(i/10000), i positive.
def baseWeight (i : Nat) : Nat :=
  if i ≥ 10000 then 0 else
  let a := 2*D*(10000-i)/10000
  let n := if i ≤ 5000 then a + ceilQ (D*(sine (2*i)+10000)) piL
           else a - D*(sine (2*i-10000)-10000)/piH
  ceilQ (Q*n*D) (sq (sine i-10000))

-- Upper bound for Q*W(u/A) by decreasingness and a .0001 grid.
def weight (u : Nat) : Nat := ceilQ (baseWeight (u*10000/T)*AA) (T*T)

def sqExp (upper : Bool) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => sqExp upper n ((a*a + (if upper then E-1 else 0))/E)

-- Enclose E*exp(-v/E) by Taylor through order four/five and 12 squarings.
def expo (upper : Bool) (v : Nat) : Nat :=
  if v ≥ 40*E then (if upper then 50000 else 0) else
  let x := if upper then v/4096 else ceilQ v 4096
  let m := 120*E^4
  let a := (E-x)*m + 60*x^2*E^3 - 20*x^3*E^2 + 5*x^4*E
  sqExp upper 12 (if upper then ceilQ a m else (a-x^5)/m)

-- Upper bound for Q*exp(-π²s/(2A²)).
def gauss (s : Nat) : Nat := ceilQ (Q*expo true (E*piL^2*s/(2*D^2*AA))) E

-- Lower bound on Q times the floor subtracted inside active cells.
def floorLower : Nat := Q*expo false (ceilQ (E*piH^2*L^2) (2*D^2*AA))/E

-- Upper bound for Q*g(i/10000), including g=0 after the first zero.
def gUp (i : Nat) : Nat :=
  if i ≥ 5000 then 0 else
  let p := expo false (ceilQ (E*piH^2*i*i) (2*D^2*100000000))
  min Q (ceilQ (Q*(sine (5000-i)+10000)*E) (D*p))

-- Upper bound on the g correction for masses 2,4,6.
def gPower (i m : Nat) : Nat :=
  let y := gUp i
  let z := mulUp y y
  if m == 2 then z else if m == 4 then mulUp z z else mulUp (mulUp z z) z

-- y = π*i/N: lower and upper bounds for E*y².
def y2lo (i N : Nat) : Nat := E*(piL*i)^2/(D*N)^2
def y2hi (i N : Nat) : Nat := ceilQ (E*(piH*i)^2) ((D*N)^2)

-- Positive part of the correcting kernel, using the signed difference before clipping.
def corr (j : Nat) : Nat :=
  let cap := ceilQ (2*E*A) (3*2800^2)
  if j == 0 then cap else
  let w := ceilQ (E*baseWeight j) Q
  min cap (ceilQ ((w-2*E*(D*10000)^2/(piH*j)^2)*A) (2800^2))

-- Lower bound for the 2j-moment from the largest entry and the remaining energy.
def moment (h b j : Nat) : Nat :=
  let v := (max h b)^2
  E*(v^j*(A-v)^(j-2) + (b^2*A-v^2)^(j-1))/(A^j*(A-v)^(j-2))

-- Extra terms in -log cos at a lower-endpoint value of E*y².
def extraLog (z m6 m8 m10 m12 : Nat) : Nat :=
  let z2 := z*z/E
  let z3 := z2*z/E
  let z4 := z3*z/E
  let z5 := z4*z/E
  let z6 := z5*z/E
  (z3*m6/45 + z4*m8*17/2520 + z5*m10*31/14175 + z6*m12*691/935550)/E

-- Scaled gain minus price on the origin cell; nonnegative sums are kept separate.
def centerTerm (N h b B m6 m8 m10 m12 i : Nat) : Nat :=
  let z := y2lo i N
  let y := y2hi (i+1) N
  let beyond := 2*h*i ≥ 1000*N
  let extra := extraLog z m6 m8 m10 m12
  let product := fun v => if beyond then 0 else expo true ((z*z/E)*v*v/(12*A)+extra)
  let gain := 2*expo false (ceilQ y 2)*(E-product B)*A/(y*B*B)
  let loss := ceilQ (corr (b*i*10000/(2800*N))*expo true (z/2)*product b) (E*E)
  gain+E-loss

-- Origin integral lower bound in billionths; reserve 10^-16 for z beyond 3.
def origin (N h b B : Nat) : Nat :=
  let f := centerTerm N h b B (moment h b 3) (moment h b 4) (moment h b 5) (moment h b 6)
  let u := sumN (3*N) f
  (u-3*N*E-N*(E/10000000000000000))*Q*A/(E*N*797885)

-- Upper bound for a projection zλ at bz≤j/1000 and mass m.
def dotUp (j b m : Nat) : Nat := Nat.sqrt (Nat.sqrt (j^4*m^3*A^4/(b*b*A)))+1

-- Pointwise bound for min(F, Π₊) on one scaled origin-to-tail interval.
def floorValue (a2 b B i : Nat) : Nat :=
  let j := i+1
  let z := max (1000*A/a2) (i*A/B)
  let d := if 3*j ≤ 2000 then z*z*(16*A-27*j*j)/(16*A*A)
    else if 3*i ≥ 2000 && j ≤ 1000 then (1000-j)^2*A/(B*B) else 0
  let price := fun v => expo true (E*piL^2*v/(2*A*D^2))
  let f := price (max d 1123600)
  if 9*j*j > 8*b*1000 then f else
  let q := dotUp j b 2
  let g := gUp ((2*A-q)*5000/A)
  let e2 := price (z*z/A+2*A-2*q)
  let e4 := price (z*z/A+4*A-2*dotUp j b 4)
  min f (max (ceilQ (e2*g*g) (Q*Q)) e4)

-- Integral upper bound for the floor, in billionths.
def weak (H b B : Nat) : Nat :=
  let a2 := min (2*H) (Nat.sqrt (Nat.sqrt (8*B*B*A))+1)
  let first := b*1000/a2
  let total := sumN (2800-first) fun k =>
    let i := k+first
    baseWeight (i*10000/2800)*floorValue a2 b B i
  ceilQ (total*A*A) (E*2800^2*b*797884)

-- Gain after paying the floor on one b-subinterval.
def credit (N h H b B : Nat) : Nat := origin N h b B - weak H b B

-- The boxed inequalities are only used on the displayed h,b domain with h² ≤ b ≤ h.
def validBox (d : BoxData) : Bool :=
  200 ≤ d.hlo && d.hlo < d.hhi && d.hhi ≤ 550 &&
  40 ≤ d.blo && d.blo < d.bhi && d.bhi ≤ 330 && d.blo ≤ d.hhi &&
  (if d.blo < 160 then d.bhi ≤ 160 else true) &&
  1000*d.blo*Nat.sqrt ((if d.blo < 160 then 7002 else 402)*AA-L*L) >
    T*A+1000*d.bhi*L

-- Scales used by projection, truncation, and transition tests.
structure Param where
  h : Nat
  H : Nat
  b : Nat
  B : Nat
  last : Nat

def params (d : BoxData) : Param :=
  ⟨1000*d.hlo,1000*d.hhi,1000*d.blo,1000*d.bhi,if d.bhi ≤ 280 then 620 else 640⟩

-- The only multiplicity-two exception through b=.33 survives this filter (ReaderMiddle).
def unlistedTwo (a : Param) (d r : Nat) : Bool :=
  d == 32 && r == 690000 && a.B > 313000 && a.H > 334000

-- Upper bound on |a·w| for an integer vector of squared norm m.
def projection (a : Param) (m : Nat) : Nat :=
  min (m*a.H) (Nat.sqrt (Nat.sqrt (a.B^2*AA*m^3))+1)

def cubeBisect (n : Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | t+1, l, r =>
    let m := (l+r)/2
    if m^3 ≤ n then cubeBisect n t m r else cubeBisect n t l m

-- Floor of A times the cube root of the maximum entry (maximum ≤84).
def cubeRoot (j : Nat) := cubeBisect (j*A^3) 24 0 (8*A)

-- Lower bound on b² from Hölder after exposing the first entry.
def bFourth (a : Param) (d j low : Nat) : Nat :=
  let s := max 1 (d-j*j)
  let y := cubeRoot j
  let x := clip (low*y/(s*A+j*(y+1))) a.h a.H
  let xx := clip (ceilQ (low*(y+1)) (s*A+j*y)) a.h a.H
  pow4 x + pow4 (low-j*xx)/(s*s*s)

-- For R>8 use both the triangle inequality and the fourth power expansion.
def unlistedCenter (a : Param) (l r d low : Nat) : Nat :=
  let w := ceilQ (2*(Nat.sqrt (a.H^2-a.b^2)+1)*r) A
  let base := (d+12*(7*d/12+1))*AA*AA/(d*AA-l*l)
  let loss := ceilQ (6*a.H^2*r^2) AA + ceilQ (4*a.H*r^3) (A*low) + ceilQ (pow4 r) (low^2)
  max (Nat.sqrt (base + w*w - loss)-w) (2828427-ceilQ (2*a.H*r) A-ceilQ (r*r) low)

-- A noncontact of this mass and maximum either fails a necessary test or starts late enough.
def centerEntry (a : Param) (l r d low high target j : Nat) : Bool :=
  let err := max (a.h*low/A-j*A) (j*A-ceilQ (a.H*high) A)
  if err^2*AA > r^2*(AA-a.h^2) then true else
  let q := bFourth a d j low
  if q > a.B^2*AA || low*max a.b (Nat.sqrt (q/AA)) ≥ target*A then true else
  let rho := if j == 1 then 714000 else 700000
  if r^2*d*AA > rho^2*(d*AA-r^2) then false else
  if j == 1 then true else
  if j == 2 then !(unlistedTwo a d r) else
  let u := unlistedCenter a l r d low
  u ≥ target || u > ceilQ (a.B*high) A

-- Check every possible maximum for a fixed even mass.
def centerMass (a : Param) (l r target d : Nat) : Bool :=
  let low := Nat.sqrt (d*AA-r^2)
  if low*a.b ≥ target*A || low > projection a d then true else
  let high := Nat.sqrt (d*AA-l^2)+1
  let j0 := max 1 ((a.h*low-r*A)/AA)
  let j1 := min (Nat.sqrt d) ((a.H*high+r*A)/AA)
  allN (j1+1-j0) fun k => centerEntry a l r d low high target (j0+k)

-- All admissible centers of the radial row satisfy bλ ≥ target/A.
def centerOK (a : Param) (l r target : Nat) : Bool :=
  let d := min (if a.b < 160000 then 7000 else 400)
    (ceilQ (target^2*AA + r^2*a.b^2) (AA*a.b^2))
  allN (d/2-1) fun i => centerMass a l r target (2*i+4)

-- A lower bound for the first possible mass of a difference.
def leastMass (a : Param) (p : Nat) : Nat → Nat → Nat
  | 0, m => m
  | k+1, m => if m*AA ≤ (projection a m)^2+p^2 then m else leastMass a p k (m+2)

-- Scaled projection lower bound G for mass at least m, before feasibility pruning.
def gapAt (a : Param) (p m : Nat) : Nat :=
  let x := m*AA-p*p
  let v := x/m
  max (a.b*Nat.sqrt x/A) (Nat.sqrt (v*v/AA*v/AA))

-- A strong cell two or more steps later must be this many A₂ units away, rounded up.
def delay (a : Param) (r : Nat) : Nat :=
  let p := r+750000
  let m := leastMass a p 48 4
  min 5 (ceilQ (Nat.sqrt (m*AA-p*p)) (projection a 2))

-- A lower line for f(y)=-log g(max(0,y)), with nonnegative slope k and intercept -c.
structure Line where
  k : Nat
  c : Nat

def logSum (z : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, p => p/(81-i-1)+logSum z i (p*z/E)

-- Lower log from 80 positive terms, slope rounded down, intercept rounded down independently.
def tangent (i : Nat) : Line :=
  let s := sine i
  let c := sine (5000-i)
  let k := A*piL*(s-10000)/(D*(c+10000))-ceilQ (A*piH^2*i) (D^2*10000)
  let K := ceilQ (A*piH*(s+10000)) (D*(c-10000))-A*piL^2*i/(D^2*10000)
  let z := (Q-gUp i)*E/Q
  ⟨k,ceilQ (K*i) 10000-logSum z 80 z*A/E⟩

def lines : List Line :=
  ⟨0,0⟩ :: [1600,2400,2800,3000,3200,3400,3500,3600,3700,3800,3900,
    4000,4100,4200,4300,4400,4450,4500,4600,4700,4800,4900,4950,4980,4990].map tangent

-- Upper tangent to v*x - c*x² on the allowed offset interval.
def profit (v lim c : Nat) : Nat :=
  let t := min lim (v*A/(2*c))
  ceilQ (c*t*t+lim*(v*A-2*c*t)) AA

-- Upper bound on the center projection q from the existence of an active point.
def cap (ls : List Line) (l high m : Nat) : Nat :=
  let lim := Nat.sqrt (L^2-l^2)+1
  let budget := ceilQ (cH*(L^2-l^2)) AA
  ls.foldl (fun u w =>
    if w.k == 0 then u else
    min u (ceilQ ((budget+profit (ceilQ (w.k*high) A) lim cL + m*w.c)*A) (m*w.k)))
    (A/2+ceilQ (high*lim) (m*A))

-- Common-slope normalized charge; p is encoded with 1 added to allow negative projections.
def charge (ls : List Line) (l p low high m : Nat) : Int :=
  let lim := Nat.sqrt (L^2-l^2)+1
  let v := ls.foldl (fun best w =>
    let t := max (absDiff (6*A) (w.k*low/A)) (absDiff (6*A) (ceilQ (w.k*high) A))
    let gain : Int := ↑(m*(w.k*p/A))
    let cost : Int := ↑(m*(w.k+w.c)+profit t lim (cL/2))
    max best (gain-cost)) (-(100000000 : Int))
  let budget := if v ≥ 0 then ceilQ (cH*(L^2-l^2)) AA else cL*(L^2-l^2)/AA
  (v*A)/budget

-- Incoming and outgoing lower/upper charges are compared after the same monotone quantizer.
def label (q : Int) : Nat := min 4 ((5*(q+A)/(3*A : Int)).toNat)

-- Packed numeric utilities. The j-th lane occupies bits [k*j,k*(j+1)).
def ones (k n : Nat) : Nat := ((1 <<< (k*n))-1)/((1 <<< k)-1)
def mask (n : Nat) : Nat := (1 <<< n)-1
def guardWord (n : Nat) : Nat := ones 32 n <<< 31
def clipLeft (p n : Nat) : Nat :=
  let q := p >>> (32*n)
  (q <<< (32*n)) + (q &&& 4294967295)*ones 32 n

-- Spread at most 512 unsigned 16-bit values to 32-bit lanes.
def spread : Nat → Nat → Nat
  | 0, p => p
  | i+1, p =>
    let w := 1 <<< i
    let m := mask (16*w) * ones (32*w) (512/w)
    spread i ((p ||| (p <<< (16*w))) &&& m)

-- Integer word A dominates B in all lanes from position start.
def dominates (n start a b : Nat) : Bool :=
  let g := guardWord n
  let m := (g >>> (32*start)) <<< (32*start)
  ((g+a-b) &&& m) == m

-- Grid of g² values, rounded up in units Q, in 32-bit lanes.
def gSquares : Nat :=
  sumN 50 fun b =>
    (sumN 100 fun i => gPower (100*b+i) 2 <<< (32*i)) <<< (3200*b)

-- Lookup with argument rounded down to a multiple of .0001.
def gLookup (table idx m : Nat) : Nat :=
  let z := (table >>> (32*idx)) &&& 4294967295
  if m == 2 then z else if m == 4 then mulUp z z else mulUp (mulUp z z) z

-- Each knot index is 10 time lanes (320 bits) after the preceding one.
def knots (a : Param) := a.last/10+1-14

-- W at all u knots for a fixed offset rectangle, small endpoint of the argument.
def kernelWord (a : Param) (left : Bool) (j : Nat) : Nat :=
  sumN (knots a) fun i =>
    let u := (i+14)*50000
    let arg := if left then u-ceilQ (a.B*(j+1)*grid) A else u+a.b*j*grid/A
    weight arg <<< (320*i)

structure Basis where
  g2 : Nat
  kernels : List Nat
  fl : Nat

-- The common packed kernels reused for this entire box.
def basis (a : Param) (left : Bool) : Basis :=
  ⟨gSquares,(List.range 212).map (kernelWord a left),floorLower⟩

-- Row-dependent Gaussian upper bounds at the nearer endpoints.
def bellWord (l : Nat) : Nat :=
  sumN 212 fun j => gauss (l*l+(j*grid)^2) <<< (32*j)

-- Numerator of all half integrals. The first zero allows stopping by monotonicity.
def integralLoop (tab fl p t m : Nat) : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | w::ws, gs, j =>
    let idx := (p+t*(j*grid)/(m*A)-A)/100
    if idx ≥ 5000 then 0 else
    let prod := mulUp (gs &&& 4294967295) (gLookup tab idx m)
    if prod ≤ fl then 0 else
    (prod-fl)*w + integralLoop tab fl p t m ws (gs >>> 32) (j+1)

-- One upward reciprocal of 797884*10^12/grid suffices for every 320-bit lane.
def normalize (n word : Nat) : Nat :=
  let scale := ceilQ (grid <<< 80) (797884*AA)
  let seeds := ones 320 n
  (((word*scale+seeds*mask 80) >>> 80) &&& (seeds*4294967295))

-- Multiplying by this triangular stencil gives all tenths without separate rounding.
def triangular : Nat := sumN 19 fun i => (10-absDiff 9 i) <<< (32*i)

-- Packed upper price in tenths of a millionth, interpolated from .05 knots.
def price (a : Param) (w : Basis) (gs p t m : Nat) : Nat :=
  let x := integralLoop w.g2 w.fl p t m w.kernels gs 0
  ((normalize (knots a) x * triangular) >>> 288) &&& mask (32*(a.last+1-140))

structure Row where
  l : Nat
  r : Nat
  start : Nat
  waitN : Nat
  gs : Nat
  endR : Nat
  startL : Nat
  vals : List Nat
deriving Inhabited

-- Validated potential word, extended left by its first valid entry and scaled by ten.
def potWord (start v : Nat) : Nat :=
  clipLeft ((10*spread 9 v) <<< (32*start)) start

-- Expand one radial row, calculate the two exterior prices and the nonconsecutive delay.
def makeRow (a : Param) (left right : Basis) (l r : Nat) (p : Pot) : Row :=
  let gs := bellWord l
  ⟨l,r,p.start,delay a r,gs,price a right gs A 0 2,price a left gs A 0 2,
    p.values.map (potWord (p.start-140))⟩

def radCuts : List Nat := [0,100,150,200,250,300,350,400,450,500,550,600,650,680,690,
                           695,700,706,720,750,800,850,900,950,1000,1060]

-- Materialize exactly the nonempty radial intervals, forcing a failed row check on mismatch.
def buildRows (a : Param) (left right : Basis) : List Nat → List Pot → List Row
  | x::y::xs, pots =>
    let l := x*1000
    let r := y*1000
    if centerOK a l r ((a.last+1)*grid) then buildRows a left right (y::xs) pots
    else
      match pots with
      | [] => [default]
      | p::ps =>
        if 140 ≤ p.start && p.start ≤ a.last && p.values.length == 30 &&
            p.values.all (fun v => v < 1 <<< (16*(a.last+1-p.start))) &&
            centerOK a l r (p.start*grid)
        then makeRow a left right l r p :: buildRows a left right (y::xs) ps
        else [default]
  | _, pots => if pots.isEmpty then [] else [default]

-- Defined even on malformed input, which fails the size checks above.
def slot (r : Row) (k f : Nat) := r.vals[k*6+f]?.getD 0

-- Check terminal and first cells and monotone relaxation of the incoming label.
def boundary (a : Param) (ceiling : Nat) (r : Row) : Bool :=
  let n := a.last+1-140
  let off := r.start-140
  r.start ≥ 140 &&
    dominates n off (ones 32 n * ceiling) (r.startL+slot r 0 0) &&
    allN 6 fun f =>
      dominates n off (slot r 4 f) r.endR &&
      allN 4 fun k => dominates n off (slot r k f) (slot r (k+1) f)

structure Transition where
  shift : Nat
  adv : Nat
  need : Nat
  allow : Nat
  right : Nat
  left : Nat

-- The next label, and the extra gap when the destination is strong.
def nextDelay (r : Row) (e : Transition) (f : Nat) := max f r.waitN - e.adv
def timeShift (a : Param) (s : Row) (e : Transition) (f : Nat) : Nat :=
  if s.r ≤ 750000 then max e.shift ((f-1)*projection a 2*a.b/(grid*A)) else e.shift

-- For each delay form all V - price - V' guard bits at once, intersecting them over delays.
def guardAcross (a : Param) (r s : Row) (e : Transition) (p : Nat) : Nat → Nat
  | 0 => guardWord (a.last+1-140)
  | f+1 =>
    let src := slot r e.allow f
    let dest := slot s e.need (nextDelay r e f)
    let delta := timeShift a s e f
    let w := guardWord (a.last+1-140)+src-e.right-((p+dest) >>> (32*delta))
    w &&& guardAcross a r s e p f

-- Verify the Bellman inequality at every source index and every compatible state.
def edgeOK (a : Param) (r s : Row) (e : Transition) : Bool :=
  if e.shift == 0 then false else
  if r.start+e.shift > a.last then true else
  let n := if s.r ≤ 750000 then e.adv+1 else 6
  let m := guardWord (a.last+1-140) >>> (32*(r.start-140)) <<< (32*(r.start-140))
  (m &&& guardAcross a r s e (clipLeft e.left (s.start-140)) n) == m

-- Both projections at the centers sum to at least 1-X²/m. Each is stored with 1 added.
def shortOK (a : Param) (ls : List Line) (left right : Basis)
    (r s : Row) (m y x : Nat) : Bool :=
  let p := (3*m*AA+r.l^2-s.r^2-x^2)/(2*m*A)
  let q := (3*m*AA+s.l^2-r.r^2-x^2)/(2*m*A)
  let total := 3*A-ceilQ (x*x) (m*A)
  let c := A+cap ls r.l x m
  let d := A+cap ls s.l x m
  if p > c || q > d || total > c+d then true else
  let shift := max (a.b*y/A) (y^3/(m*(Nat.sqrt (m*AA)+1)*A)) / grid
  if r.start+shift > a.last then true else
  let p := max p (total-d)
  let q := max q (total-c)
  let allow := label ((A : Int)-charge ls r.l p y x m)
  let need := label (charge ls s.l q y x m)
  let adv := min 5 (ceilQ x (projection a 2))
  let costR := price a right r.gs p y m
  let costL := price a left s.gs q y m
  edgeOK a r s ⟨shift,adv,need,allow,costR,costL⟩

-- Steps from the top, splitting at the first grid advance in the lower band.
def stepSize (a : Param) (m d x : Nat) : Nat :=
  let w := if m == 2 then
             if d-x < 1000 then 15000 else if d-x < 20000 then 30000
             else if d-x < 80000 then 50000 else 80000
           else if m == 4 then 100000 else 240000
  if a.b < 160000 && x*a.b > grid*A && (x-w)*a.b < grid*A then
    let step := x-ceilQ (grid*A) a.b
    if step == 0 then 1000 else step
  else w

-- Exhaust [low,d] by adjacent intervals. Failure to reach low rejects the certificate.
def stepsOK (a : Param) (ls : List Line) (left right : Basis)
    (r s : Row) (m low d : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, x =>
    if x < low then true else
    let y := max low (x-stepSize a m d x)
    shortOK a ls left right r s m y x &&
      (y == low || stepsOK a ls left right r s m low d k y)

-- One far transition covers all larger masses; no correction or label is required.
def massesOK (a : Param) (ls : List Line) (left right : Basis) (r s : Row) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, m =>
    let p := r.r+s.r
    if m == 8 || gapAt a p m ≥ 800000 then
      let shift := gapAt a p (leastMass a p ((100-m)/2) m) / grid
      edgeOK a r s ⟨shift,5,0,4,r.endR,s.startL⟩
    else
      let low := Nat.sqrt (m*AA-p*p)
      let d := projection a m
      stepsOK a ls left right r s m low d 48 d &&
      massesOK a ls left right r s (k : Nat) (m+2)

-- All outgoing transitions of one source row.
def sourceOK (a : Param) (ls : List Line) (left right : Basis) (rows : List Row) (r : Row) : Bool :=
  rows.all (massesOK a ls left right r · 4 2)

-- The default credit mesh suffices away from five endpoint pairs.
def budgetN (d : BoxData) : Nat :=
  if d.hlo == 380 && d.blo == 305 then 4000 else 2000

def budgetStep (d : BoxData) : Nat :=
  if (d.hlo == 200 && d.blo == 40) || (d.hlo == 370 && d.blo == 310) then 5
  else if ((d.hlo == 380 || d.hlo == 390) && d.blo == 305) ||
      (d.hlo == 400 && d.blo == 310) then 4
  else 10

theorem budgetN_pos (d : BoxData) : 0 < budgetN d := by
  unfold budgetN
  split <;> decide

theorem budgetStep_pos (d : BoxData) : 0 < budgetStep d := by
  unfold budgetStep
  split <;> first | decide | split <;> decide

-- Require an actual credit in each subinterval, rather than trusting an input value.
def budgets (d : BoxData) (threshold : Nat) : Bool :=
  let N := budgetN d
  let w := budgetStep d
  allN (ceilQ (d.bhi-d.blo) w) fun k =>
    let b := d.blo+w*k
    credit N d.hlo d.hhi b (min (b+w) d.bhi) > threshold*100

-- A single normalized upper bound, in tenths of a millionth, for all starting cells.
def initialBound (rows : List Row) : Nat :=
  rows.foldl (fun b r =>
    let w := (r.startL+slot r 0 0) >>> (32*(r.start-140))
    max b (w &&& 4294967295)) 0

-- Whole-box check through .33. Inputs are endpoints and the compact potential words only.
def check (d : BoxData) : Bool :=
  validBox d &&
  let a := params d
  let left := basis a true
  let right := basis a false
  let rows := buildRows a left right radCuts d.pots
  let threshold := initialBound rows
  rows.all (boundary a threshold) &&
    budgets d threshold &&
    rows.all (sourceOK a lines left right rows)
