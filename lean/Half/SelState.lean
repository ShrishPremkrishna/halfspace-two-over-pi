import Half.SelSides

/-! # Real interface of the ordered-cell upper potential

The grid index is only a lower bound. No monotonicity in that index
or in the memory coordinate is assumed. -/

namespace Halfspace.Two.Sel.Path
open Real
noncomputable section

def mark (x : ℝ) : ℕ := min 4 ⌊5*(x+1)/3⌋₊

lemma mark_mono : Monotone mark := by
  intro x y h
  exact min_le_min le_rfl (Nat.floor_mono (by linarith))

/-- A positive memory f means a strict remaining distance above (f-1) A. -/
def Beyond (A : ℝ) (f : ℕ) (d : ℝ) := f = 0 ∨ ((f:ℝ)-1)*A < d

def pass (f g v : ℕ) := max f g - v

lemma beyond_span {A d : ℝ} {v f limit : ℕ} (hA : 0 < A)
    (hf : f ≤ limit) (hh : Beyond A f d) (hv : v = limit ∨ d ≤ v*A) : f ≤ v := by
  rcases hv with rfl|hv
  · exact hf
  rcases hh with rfl|hh
  · exact Nat.zero_le _
  by_contra! h
  have hi : (v:ℝ)+1 ≤ f := by exact_mod_cast h
  linarith only [hh,hv,mul_le_mul_of_nonneg_right hi hA.le]

lemma beyond_pass {A d t : ℝ} {v f g limit : ℕ} (hf : f ≤ limit) (hg : g ≤ limit)
    (hh : Beyond A f d) (hj : Beyond A g d) (hv : v = limit ∨ t ≤ v*A) :
    Beyond A (pass f g v) (d-t) := by
  by_cases h : max f g ≤ v
  · exact Or.inl (Nat.sub_eq_zero_of_le h)
  have hu := hv.resolve_left (fun he => h (he.symm ▸ max_le hf hg))
  have hx : Beyond A (max f g) d := by
    rcases le_total f g with hfg|hfg
    · rwa [max_eq_right hfg]
    rwa [max_eq_left hfg]
  rcases hx with hx|hx
  · omega
  right
  rw [pass, Nat.cast_sub (le_of_not_ge h)]
  linarith

structure Edge where
  allow : ℕ
  need : ℕ
  span : ℕ
  base : ℝ
  delta : ℕ → ℕ
  right : ℕ → ℝ
  left : ℕ → ℝ

structure Table (ρ : Type*) where
  grid : ℝ
  last : ℕ
  A : ℝ
  b₀ : ℝ
  limit : ℕ
  slope : ℝ
  start : ρ → ℕ
  strong : ρ → Prop
  guardSteps : ρ → ℕ
  left : ρ → ℕ → ℝ
  right : ρ → ℕ → ℝ
  edge : ρ → ρ → Edge → Prop
  V : ρ → ℕ → ℕ → ℕ → ℝ
  budget : ℝ

variable {ρ : Type*}

def dest (s : Table ρ) (j : ρ) (e : Edge) (t f : ℕ) := max (s.start j) (t+e.delta f)

structure Verified (s : Table ρ) : Prop where
  grid : 0 < s.grid
  A : 0 < s.A
  b₀ : 0 ≤ s.b₀
  empty : 0 ≤ s.budget
  guardBound : ∀ i, s.guardSteps i ≤ s.limit
  labels : ∀ i j e, s.edge i j e → e.need ≤ 4 ∧ e.allow ≤ 4
  first : ∀ i, s.start i ≤ s.last →
    s.left i (s.start i) + s.V i (s.start i) 0 0 ≤ s.budget
  finish : ∀ i t k f, s.start i ≤ t → t ≤ s.last → k ≤ 4 → f ≤ s.limit →
    s.right i t ≤ s.V i t k f
  mono : ∀ i t k k' f, s.start i ≤ t → t ≤ s.last → k ≤ k' → k' ≤ 4 → f ≤ s.limit →
    s.V i t k' f ≤ s.V i t k f
  shift : ∀ i j e, s.edge i j e → ∀ f ≤ s.limit, (s.strong j → f ≤ e.span) →
    s.grid*e.delta f ≤ e.base ∨
      (s.strong j ∧ s.grid*e.delta f ≤ ((f-1:ℕ):ℝ)*s.b₀*s.A)
  move : ∀ i j e, s.edge i j e → ∀ t f, s.start i ≤ t → t ≤ s.last →
    f ≤ s.limit → (s.strong j → f ≤ e.span) → dest s j e t f ≤ s.last →
    e.right t + e.left (dest s j e t f) +
      s.V j (dest s j e t f) e.need (pass f (s.guardSteps i) e.span) ≤
        s.V i t e.allow f

structure Cell (ρ : Type*) where
  row : ρ
  center : ℝ
  left : ℝ
  right : ℝ
  offset : ℝ
  room : ℝ
  lossL : ℝ
  lossR : ℝ

def ValidIndex (s : Table ρ) (b : ℝ) (x : Cell ρ) (t : ℕ) :=
  s.start x.row ≤ t ∧ s.grid*t ≤ b*x.center

structure CellOK (s : Table ρ) (b : ℝ) (x : Cell ρ) : Prop where
  start : s.grid*s.start x.row ≤ b*x.center
  stop : b*x.center < s.grid*((s.last:ℝ)+1)
  room : 0 < x.room
  joint : x.lossL + x.lossR + (π^2/2)*x.offset^2 ≤ x.room
  left : x.left ≤ s.left x.row (s.start x.row)
  right : ∀ t, ValidIndex s b x t → x.right ≤ s.right x.row t

def Incoming (s : Table ρ) (x : Cell ρ) (k : ℕ) :=
  k = 0 ∨ ∃ B : ℝ, k ≤ mark B ∧ B*x.room - s.slope*x.offset ≤ x.lossL + (π^2/4)*x.offset^2

def Outgoing (s : Table ρ) (x : Cell ρ) (k : ℕ) :=
  k = 4 ∨ ∃ B : ℝ, mark (1-B) ≤ k ∧ B*x.room + s.slope*x.offset ≤ x.lossR + (π^2/4)*x.offset^2

structure Faces (s : Table ρ) (b : ℝ) (x y : Cell ρ) (e : Edge) : Prop where
  edge : s.edge x.row y.row e
  base : e.base ≤ b*(y.center-x.center)
  span : e.span = s.limit ∨ y.center-x.center ≤ e.span*s.A
  out : Outgoing s x e.allow
  entry : Incoming s y e.need
  right : ∀ t, ValidIndex s b x t → x.right ≤ e.right t
  left : ∀ t, ValidIndex s b y t → y.left ≤ e.left t

variable {s : Table ρ} {b : ℝ} {x y : Cell ρ} {e : Edge} {k k' t f : ℕ}

lemma compatible (hx : CellOK s b x) (hk : k ≤ 4) (hi : Incoming s x k) (ho : Outgoing s x k') :
    k ≤ k' := by
  rcases hi with rfl|⟨B,hB,hl⟩
  · exact Nat.zero_le _
  rcases ho with rfl|⟨C,hC,hr⟩
  · exact hk
  refine hB.trans ((mark_mono ?_).trans hC)
  apply le_of_mul_le_mul_right _ hx.room
  linarith only [hl,hr,hx.joint]

lemma ValidIndex.le_last (h : ValidIndex s b x t) (hs : Verified s) (hx : CellOK s b x) :
    t ≤ s.last := by
  have hh := lt_of_mul_lt_mul_left (h.2.trans_lt hx.stop) hs.grid.le
  by_contra! he
  have : (s.last:ℝ)+1 ≤ t := by exact_mod_cast he
  linarith

lemma Faces.advance (he : Faces s b x y e) (hs : Verified s) (hb : s.b₀ ≤ b)
    (hxy : x.center < y.center) (hy : CellOK s b y) (ht : ValidIndex s b x t)
    (hf : f ≤ s.limit) (hg : s.strong y.row → Beyond s.A f (y.center-x.center)) :
    (s.strong y.row → f ≤ e.span) ∧ ValidIndex s b y (dest s y.row e t f) := by
  have hv := fun h => beyond_span hs.A hf (hg h) he.span
  refine ⟨hv,le_max_left _ _,?_⟩
  rw [dest,Nat.cast_max,mul_max_of_nonneg _ _ hs.grid.le]
  refine max_le hy.start ?_
  have hh : s.grid*e.delta f ≤ b*(y.center-x.center) := by
    rcases hs.shift _ _ _ he.edge f hf hv with h|⟨hstrong,h⟩
    · exact h.trans he.base
    have hn : ((f-1:ℕ):ℝ)*s.A ≤ y.center-x.center := by
      rcases Nat.eq_zero_or_pos f with h₀|hp
      · simpa [h₀] using sub_nonneg.mpr hxy.le
      rw [Nat.cast_sub hp,Nat.cast_one]
      exact ((hg hstrong).resolve_left hp.ne').le
    rw [mul_right_comm] at h
    exact h.trans ((mul_le_mul hn hb hs.b₀ (sub_nonneg.mpr hxy.le)).trans_eq (mul_comm _ _))
  rw [Nat.cast_add]
  linarith only [hh, ht.2]

end
end Halfspace.Two.Sel.Path
