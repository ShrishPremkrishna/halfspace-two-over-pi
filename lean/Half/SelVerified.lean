import Half.SelRowCover

/-! # The scalar Bellman checks give a verified real potential

Use Row itself as the vertex type. Outside the checked list there is
no legal index and no edge. This also covers the empty list. -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

def money (v : ℕ) : ℝ := (v:ℝ)/10000000
def spacing : ℝ := (grid:ℝ)/A

def stepDelta (p : Param) (s : Row) (shift f : ℕ) :=
  if s.r ≤ 750000 then max shift ((f-1)*projection p 2*p.b/(grid*A)) else shift

def realEdge (p : Param) (s : Row) (shift adv need allow : ℕ)
    (right left : ℕ → ℕ) : Path.Edge :=
  ⟨allow,need,adv,spacing*shift,stepDelta p s shift,
    fun t => money (right t),fun t => money (left t)⟩

def admits (p : Param) (rows : List Row) (r s : Row) (e : Path.Edge) :=
  r ∈ rows ∧ s ∈ rows ∧ ∃ shift adv need allow right left,
    need ≤ 4 ∧ allow ≤ 4 ∧ ScalarEdge p r s shift adv need allow right left ∧
      e = realEdge p s shift adv need allow right left

open Classical in
def rowStart (p : Param) (rows : List Row) (r : Row) :=
  if r ∈ rows then r.start else p.last+1

def asTable (p : Param) (rows : List Row) (C : ℕ) : Path.Table Row where
  grid := spacing
  last := p.last
  A := (projection p 2:ℝ)/A
  b₀ := (p.b:ℝ)/A
  limit := 5
  slope := 6
  start := rowStart p rows
  strong := fun r => r.r ≤ 750000
  guardSteps := fun r => min 5 r.waitN
  left := fun r t => money (scalarPrice p true r.l A 0 2 t)
  right := fun r t => money (scalarPrice p false r.l A 0 2 t)
  edge := admits p rows
  V := fun r t k f => money (V r t k f)
  budget := money C

variable {p : Param} {rows : List Row} {C : ℕ} {H β : ℝ} {r s : Row}

lemma spacing_pos : 0 < spacing := by norm_num [spacing,grid,A]

lemma proj_two_pos (hd : Bounds p H β) : 0 < projection p 2 := by
  have h₁ : 0 < (p.H:ℝ) := by
    have hp := apos
    have h₂ : 0 < p.h := lt_of_lt_of_le (by decide) hd.hmin
    have h₃ := (lt_of_lt_of_le (by positivity : 0 < (p.h:ℝ)/A) hd.hlo).trans_le hd.hhi
    rw [lt_div_iff₀ hp,zero_mul] at h₃; exact h₃
  have : 0 < p.H := by exact_mod_cast h₁
  unfold projection
  exact lt_min (by positivity) (Nat.succ_pos _)

lemma row_start_eq (p : Param) (hr : r ∈ rows) : rowStart p rows r = r.start := by
  rw [rowStart,ite_eq_left hr]

lemma valid_start {t : ℕ} (h₁ : rowStart p rows r ≤ t) (h₂ : t ≤ p.last) :
    r ∈ rows ∧ r.start ≤ t := by
  unfold rowStart at h₁
  split at h₁
  · exact ⟨by assumption,h₁⟩
  omega

lemma guard_steps (h : ScalarRow p C r) : min 5 r.waitN = r.waitN := by
  rw [h.delay_eq]
  exact min_eq_right (min_le_left _ _)

lemma delta_bound (p : Param) (s : Row) (shift f : ℕ) :
    spacing*stepDelta p s shift f ≤ spacing*shift ∨
      s.r ≤ 750000 ∧ spacing*stepDelta p s shift f ≤
        ((f-1:ℕ):ℝ)*(p.b/A)*((projection p 2:ℝ)/A) := by
  have ha := apos
  have hg : 0 < (grid:ℝ) := by norm_num [grid]
  rw [stepDelta]
  split
  next h =>
    rcases le_total ((f-1)*projection p 2*p.b/(grid*A)) shift with hl|hl
    · exact Or.inl (by rw [max_eq_left hl])
    right
    refine ⟨h,?_⟩
    rw [max_eq_right hl]
    refine (mul_le_mul_of_nonneg_left (down_le _ _) spacing_pos.le).trans_eq ?_
    unfold spacing
    simp only [Nat.cast_mul]
    field_simp
  exact Or.inl le_rfl

lemma money_add {x y z : ℕ} (h : x+y ≤ z) : money x + money y ≤ money z := by
  rw [money,money,money,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

lemma money_three {x y z w : ℕ} (h : x+y+z ≤ w) :
    money x + money y + money z ≤ money w := by
  simp only [money,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem verified (hd : Bounds p H β) (hrows : ∀ r ∈ rows, ScalarRow p C r) :
    Path.Verified (asTable p rows C) := by
  have hp := apos
  have h₂ := proj_two_pos hd
  refine ⟨spacing_pos,show 0 < (projection p 2:ℝ)/A by positivity,
    show 0 ≤ (p.b:ℝ)/A by positivity,show 0 ≤ money C by unfold money; positivity,
    fun _ => min_le_left _ _,?_,?_,?_,?_,?_,?_⟩
  · rintro r s _ ⟨_,_,_,_,_,_,_,_,hn,ha,_,rfl⟩
    exact ⟨hn,ha⟩
  · intro r h
    obtain ⟨hr,_⟩ := valid_start h (le_refl p.last)
    simp only [asTable,row_start_eq p hr]
    exact money_add (hrows r hr).first
  · intro r t k f hl hu hk hf
    obtain ⟨hr,h⟩ := valid_start hl hu
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((hrows r hr).finish t k f h hu hk hf))
      (by norm_num : (0:ℝ) ≤ 10000000)
  · intro r t k k' f hl hu hk hk' hf
    obtain ⟨hr,h⟩ := valid_start hl hu
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((hrows r hr).mono t k k' f h hu hk hk' hf))
      (by norm_num : (0:ℝ) ≤ 10000000)
  · rintro r s _ ⟨_,_,shift,_,_,_,_,_,_,_,_,rfl⟩ f _ _
    exact delta_bound p s shift f
  · rintro r s _ ⟨hr,hs,shift,adv,need,allow,right,left,_,_,h,rfl⟩ t f hl hu hf hv hz
    simp only [Path.dest,asTable,row_start_eq p hr,row_start_eq p hs,realEdge,
      guard_steps (hrows r hr),Path.pass] at hl hz ⊢
    exact money_three (h.2 t f hl hu hf hv hz)

end
end Halfspace.Two.Sel.Middle
