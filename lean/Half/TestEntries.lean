import Half.TestGuard

/-! # Integer Gram entries

Use units of 1/(4 T⁴ Z) before multiplying by the tangent coefficient,
where T is the scale and Z the number of active ties. U,V,S encode the
cubic added in the block direction, in units of 1/(T⁴ Z). -/
namespace Halfspace.Two.Test
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {p : Plan}

structure Cubic where
  U : ℕ → ℕ → ℕ → ℤ
  V : ℕ → ℕ → ℤ
  S : ℕ → ℤ
  swap : ∀ a b c, U a b c = U b a c
  swap' : ∀ a b c, U a b c = U a c b
  U0 : ∀ a b, U a b 0 = 0
  V0 : ∀ a, V a 0 = 0
  S0 : S 0 = 0

def Plan.A (p : Plan) := 3 * p.height^2 * p.scale^2
def Plan.H (p : Plan) := 2 * p.height^3 * (p.slope + p.drift)
def Plan.T (p : Plan) := p.scale^4

def diag (g : Groups) (p : Plan) (f : Cubic) (a : ℕ) : ℤ :=
  4 * ((p.A - p.T - p.H) * count g + a * f.S a)

def twice (g : Groups) (p : Plan) (f : Cubic) (a b : ℕ) : ℤ :=
  2 * ((p.A - 3*p.T - p.H) * count g + b * f.V a b + a * f.V b a)

def triple (g : Groups) (p : Plan) (f : Cubic) (a b : ℕ) : ℤ :=
  (2*p.A - 4*p.T) * numerator g [a,b] + 2*a*f.V a b + b*f.S a

def once (g : Groups) (p : Plan) (f : Cubic) (a b c : ℕ) : ℤ :=
  (p.A - 6*p.T) * numerator g [b,c] + 12*a*f.U a b c + b*f.V a c + c*f.V a b

def distinct (g : Groups) (p : Plan) (f : Cubic) (a b c d : ℕ) : ℤ :=
  4 * (a*f.U b c d + b*f.U a c d + c*f.U a b d + d*f.U a b c -
    p.T * numerator g [a,b,c,d])

/-- The two pairings which separate a repeated position receive the
whole coefficient when the third pairing has a disjoint diagonal. -/
def matrix (w : Fin n → ℕ) (g : Groups) (p : Plan) (f : Cubic) : Gram n := fun i j k l =>
  let a := w i
  let b := w j
  let c := w k
  let d := w l
  if i = j then
    if k = l then if i = k then diag g p f a else 0
    else if i = k then triple g p f a d else if i = l then triple g p f a c else 0
  else if k = l then
    if k = i then triple g p f c b else if k = j then triple g p f c a else 0
  else if i = k then
    if j = l then twice g p f a b else once g p f a b d
  else if i = l then
    if j = k then twice g p f a b else once g p f a b c
  else if j = k then once g p f b a d
  else if j = l then once g p f b a c
  else distinct g p f a b c d

lemma numerator_perm (hw : Matches w g) (hv : Valid w g p)
    {l s : List (Fin n)} (hl : l.Nodup) (he : l.Perm s) :
    numerator g (l.map w) = numerator g (s.map w) := by
  have hc : charList l = charList s := by
    funext x
    exact (he.map fun i => sg (x i)).prod_eq
  have hh := hw.moment_eq hv.even hl
  rw [hc, hw.moment_eq hv.even (he.nodup_iff.mp hl)] at hh
  have hz := hv.count_pos
  exact_mod_cast (div_left_inj₀ (by positivity : (count g : ℝ) ≠ 0)).mp hh.symm

lemma once_swap (hw : Matches w g) (hv : Valid w g p) (f : Cubic)
    (i j l : Fin n) (h : j ≠ l) :
    once g p f (w i) (w j) (w l) = once g p f (w i) (w l) (w j) := by
  have he := numerator_perm hw hv (l := [j,l]) (s := [l,j]) (by simp [h])
    (List.Perm.swap ..)
  simp only [List.map_cons, List.map_nil] at he
  rw [once, once, he, f.swap' (w i) (w j) (w l)]
  ring

lemma twice_swap (g : Groups) (p : Plan) (f : Cubic) (a b : ℕ) :
    twice g p f a b = twice g p f b a := by unfold twice; ring

lemma matrix_swap (hw : Matches w g) (hv : Valid w g p) (f : Cubic)
    (i j k l : Fin n) :
    matrix w g p f i j k l = matrix w g p f k l i j := by
  have hd (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
      (hjl : j ≠ l) (hkl : k ≠ l) :
      distinct g p f (w i) (w j) (w k) (w l) = distinct g p f (w k) (w l) (w i) (w j) := by
    have he := numerator_perm hw hv (l := [i,j,k,l]) (s := [k,l,i,j])
      (by simp [*]) (List.perm_append_comm (l₁ := [i,j]) (l₂ := [k,l]))
    simp only [List.map_cons, List.map_nil] at he
    simp only [distinct, he, f.swap, f.swap']
    ring
  have hs := once_swap hw hv f
  have ht := twice_swap g p f
  unfold matrix
  dsimp only
  grind

lemma matrix_rev (hw : Matches w g) (hv : Valid w g p) (f : Cubic)
    (i j k l : Fin n) :
    matrix w g p f i j k l = matrix w g p f j i k l := by
  have hd (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
      (hjl : j ≠ l) (hkl : k ≠ l) :
      distinct g p f (w i) (w j) (w k) (w l) = distinct g p f (w j) (w i) (w k) (w l) := by
    have he := numerator_perm hw hv (l := [i,j,k,l]) (s := [j,i,k,l])
      (by simp [*]) (List.Perm.swap ..)
    simp only [List.map_cons, List.map_nil] at he
    simp only [distinct, he, f.swap]
    ring
  have ht := twice_swap g p f
  unfold matrix
  dsimp only
  grind

end Halfspace.Two.Test
