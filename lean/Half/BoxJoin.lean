import Half.BoxCheck

/-! Small composition rules for kernel certificates. Every concrete value is
proved equal to the result of its defining computation before it is reused. -/
namespace Halfspace.Two.Sel.Middle.Join

def block (f : Nat → Nat) (start count : Nat) := sumN count fun j => f (start+j)

theorem block_join (f : Nat → Nat) (i n : Nat) :
    sumN (i+n) f = sumN i f + block f i n := by
  unfold block
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [← Nat.add_assoc, sumN, ih, sumN.eq_2 (fun j => f (i+j)) n]
    omega

theorem sum_step {f : Nat → Nat} {i n x y : Nat}
    (hx : sumN i f = x) (hy : block f i n = y) : sumN (i+n) f = x+y := by
  rw [block_join, hx, hy]

theorem sum_first {f : Nat → Nat} {n x : Nat} (hx : block f 0 n = x) : sumN n f = x := by
  simpa [block] using hx

def gPart (b : Nat) :=
  (sumN 100 fun i => gPower (100*b+i) 2 <<< (32*i)) <<< (3200*b)

def originF (N h b B : Nat) :=
  centerTerm N h b B (moment h b 3) (moment h b 4) (moment h b 5) (moment h b 6)

def width (H B : Nat) := min (2*H) (Nat.sqrt (Nat.sqrt (8*B*B*A))+1)

def first (H b B : Nat) := b*1000/width H B

def weakF (H b B k : Nat) :=
  let i := k + first H b B
  baseWeight (i*10000/2800) * floorValue (width H B) b B i

def fromSums (N b u v : Nat) :=
  (u-3*N*E-N*(E/10000000000000000))*Q*A/(E*N*797885) -
    ceilQ (v*A*A) (E*2800^2*b*797884)

theorem credit_step {N h H b B u v c : Nat}
    (ho : sumN (3*N) (originF N h b B) = u)
    (hw : sumN (2800-first H b B) (weakF H b B) = v)
    (hc : decide (fromSums N b u v > c*100) = true) :
    decide (credit N h H b B > c*100) = true := by
  subst u v
  exact hc

theorem all_step {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (h : f x = true) (hs : xs.all f = true) : (x::xs).all f = true := by
  simp only [List.all_cons, h, hs, Bool.and_self]

theorem allN_step {f : Nat → Bool} {n : Nat}
    (h : f n = true) (hs : allN n f = true) : allN (n+1) f = true := by
  rw [allN, h, hs, Bool.and_self]

def lineData (l : Line) := (l.k,l.c)

theorem lines_eq {ts : List Line} (h : lines.map lineData = ts.map lineData) :
    lines = ts := by
  have he (l : List Line) : (l.map lineData).map (fun p => Line.mk p.1 p.2) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.map_cons, ih]; rfl
  rw [← he lines, h, he]

theorem kernel_step {a : Param} {left : Bool} {j n x : Nat} {xs : List Nat}
    (h : kernelWord a left j = x)
    (hs : (List.range' (j+1) n).map (kernelWord a left) = xs) :
    (List.range' j (n+1)).map (kernelWord a left) = x::xs := by
  rw [List.range', List.map_cons, h, hs]

theorem kernel_list {a : Param} {left : Bool} {ks : List Nat}
    (h : (List.range' 0 212).map (kernelWord a left) = ks) :
    (List.range 212).map (kernelWord a left) = ks := by
  rw [List.range_eq_range', h]

theorem basis_eq {a : Param} {left : Bool} {g fl : Nat} {ks : List Nat}
    (hg : sumN 50 gPart = g) (hk : (List.range 212).map (kernelWord a left) = ks)
    (hf : floorLower = fl) : basis a left = ⟨g,ks,fl⟩ := by
  subst g ks fl
  rfl

def cached (a : Param) (l r : Nat) (p : Pot) (gs e s : Nat) : Row :=
  ⟨l,r,p.start,delay a r,gs,e,s,p.values.map (potWord (p.start-140))⟩

theorem cached_eq {a : Param} {left right : Basis} {l r gs e s : Nat} {p : Pot}
    (hg : bellWord l = gs) (he : price a right gs A 0 2 = e)
    (hs : price a left gs A 0 2 = s) :
    makeRow a left right l r p = cached a l r p gs e s := by
  subst gs e s
  rfl

theorem rows_step {a : Param} {left right : Basis} {x y : Nat} {xs : List Nat}
    {p : Pot} {ps : List Pot} {r : Row} {rs : List Row}
    (hn : centerOK a (x*1000) (y*1000) ((a.last+1)*grid) = false)
    (hp : (140 ≤ p.start && p.start ≤ a.last && p.values.length == 30 &&
            p.values.all (fun v => v < 1 <<< (16*(a.last+1-p.start))) &&
            centerOK a (x*1000) (y*1000) (p.start*grid)) = true)
    (hr : makeRow a left right (x*1000) (y*1000) p = r)
    (hs : buildRows a left right (y::xs) ps = rs) :
    buildRows a left right (x::y::xs) (p::ps) = r::rs := by
  simp only [buildRows, hn, Bool.false_eq_true, ↓reduceIte, hp, hr, hs]

theorem rows_skip {a : Param} {left right : Basis} {x y : Nat} {xs : List Nat}
    {ps : List Pot} {rs : List Row}
    (hn : centerOK a (x*1000) (y*1000) ((a.last+1)*grid) = true)
    (hs : buildRows a left right (y::xs) ps = rs) :
    buildRows a left right (x::y::xs) ps = rs := by
  simp only [buildRows, hn, ↓reduceIte, hs]

theorem join_box {d : BoxData} {a : Param} {ts : List Line} {left right : Basis}
    {rs : List Row} {c : Nat}
    (hv : validBox d = true) (ha : params d = a) (ht : lines = ts)
    (hl : basis a true = left) (hr : basis a false = right)
    (hs : buildRows a left right radCuts d.pots = rs) (hi : initialBound rs = c)
    (hb : rs.all (boundary a c) = true) (hc : budgets d c = true)
    (he : rs.all (sourceOK a ts left right rs) = true) : check d = true := by
  simp only [check, hv, ha, ht, hl, hr, hs, hi, hb, hc, he, Bool.and_self]

end Halfspace.Two.Sel.Middle.Join
