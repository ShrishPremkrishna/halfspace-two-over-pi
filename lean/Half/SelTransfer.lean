import Half.SelOrdered

/-! # From box inequalities in real units to the ordered potential

The checker supplies estimates for individual rows and edges. This file
chooses a single active witness per cell. Both incident charges use that
same witness, while the half costs integrate over the whole cell. -/

namespace Halfspace.Two.Sel.Path
open Real MeasureTheory Finset
noncomputable section

variable {ρ : Type*} {n : ℕ}

structure Layout (ρ : Type*) (n : ℕ) where
  row : (Fin n → ℤ) → ρ
  lower : ρ → ℝ

def room (L l : ℝ) := (π^2/2)*(L^2-l^2)

/-- The left and right integrals here and in EdgeFit are normalized by κ. -/
structure RowFit (s : Table ρ) (a : Fin n → ℝ) (T b D L : ℝ)
    (k : Fin n → ℤ) (i : ρ) (l : ℝ) : Prop where
  nonneg : 0 ≤ l
  radial : l ≤ radius a k
  start : s.grid*s.start i ≤ b*score a k
  stop : b*score a k < s.grid*((s.last:ℝ)+1)
  left : Path.left a T b D L k ≤ s.left i (s.start i)
  right : ∀ t, s.start i ≤ t → s.grid*t ≤ b*score a k →
    Path.right a T b D L k ≤ s.right i t

/-- Projection at k towards l. The projected argument equals (4.4)'s
q + tx/m by edge_component. The reverse direction uses the opposite sign. -/
def loss (a : Fin n → ℝ) (k l : Fin n → ℤ) (z : ℝ) :=
  jumpLoss (miss a z) (l-k)

structure EdgeFit (s : Table ρ) (a : Fin n → ℝ) (T b D L : ℝ)
    (k l : Fin n → ℤ) (i j : ρ) (r r' : ℝ) (e : Edge) : Prop where
  listed : s.edge i j e
  base : e.base ≤ b*(score a l-score a k)
  span : e.span = s.limit ∨ score a l-score a k ≤ e.span*s.A
  out : e.allow = 4 ∨ ∃ B : ℝ, mark (1-B) ≤ e.allow ∧
    ∀ z ∈ part a T b D L k, B*room L r + s.slope*(z-score a k) ≤
      loss a k l z + (π^2/4)*(z-score a k)^2
  entry : e.need = 0 ∨ ∃ B : ℝ, e.need ≤ mark B ∧
    ∀ z ∈ part a T b D L l, B*room L r' - s.slope*(z-score a l) ≤
      loss a l k z + (π^2/4)*(z-score a l)^2
  right : ∀ t, s.start i ≤ t → s.grid*t ≤ b*score a k →
    Path.right a T b D L k ≤ e.right t
  left : ∀ t, s.start j ≤ t → s.grid*t ≤ b*score a l →
    Path.left a T b D L l ≤ e.left t

structure Fits (s : Table ρ) (a : Fin n → ℝ) (T b D L : ℝ) (v : Layout ρ n) : Prop where
  single : ∀ k, Hit a T b D L k → RowFit s a T b D L k (v.row k) (v.lower (v.row k))
  pair : ∀ k l, Hit a T b D L k → Hit a T b D L l → k ≤ l → score a k < score a l →
    ∃ e, EdgeFit s a T b D L k l (v.row k) (v.row l)
      (v.lower (v.row k)) (v.lower (v.row l)) e
  guard : ∀ k l, Hit a T b D L k → Hit a T b D L l → score a k < score a l →
    4 ≤ mass (l-k) → s.strong (v.row l) →
      Beyond s.A (s.guardSteps (v.row k)) (score a l-score a k)

def point (a : Fin n → ℝ) (T b D L : ℝ) (v : Layout ρ n) (k : Fin n → ℤ) (z : ℝ) : Cell ρ :=
  ⟨v.row k, score a k, left a T b D L k, right a T b D L k, z-score a k,
    room L (v.lower (v.row k)), sideLoss (-miss a z), sideLoss (miss a z)⟩

variable {s : Table ρ} {a : Fin n → ℝ} {T b D L : ℝ} {k l : Fin n → ℤ} {v : Layout ρ n}
  {z z' : ℝ}

lemma Fits.valid (h : Fits s a T b D L v) (ha : dot a a = 1)
    (hz : z ∈ part a T b D L k) : CellOK s b (point a T b D L v k z) := by
  have hf := h.single k ⟨z,hz⟩
  have he : nearest a z = k := hz.2
  have hj := active_budget ha hz.1 hf.nonneg (by rw [he]; exact hf.radial)
  rw [he] at hj
  have hp := miss_strict (excess_near hz.1).1.2
  have hi := sideLoss_nonneg hp
  have hu := sideLoss_nonneg (e := -miss a z) (fun i => by simpa using hp i)
  exact ⟨hf.start,hf.stop,lt_of_le_of_lt (by positivity) hj,hj.le,hf.left,
    fun t ht => hf.right t ht.1 ht.2⟩

lemma Fits.faces (h : Fits s a T b D L v) (h₀ : ∀ i, 0 ≤ a i)
    (hz : z ∈ part a T b D L k) (hz' : z' ∈ part a T b D L l)
    (hkl : score a k < score a l) :
    ∃ e, Faces s b (point a T b D L v k z) (point a T b D L v l z') e := by
  have hk : Hit a T b D L k := ⟨z,hz⟩
  have hl : Hit a T b D L l := ⟨z',hz'⟩
  have hw := Hit.ordered h₀ hk hl hkl.le
  have hm : 0 < mass (l-k) := by
    have := mass_increment hk hl (by rintro rfl; exact lt_irrefl _ hkl)
    linarith
  obtain ⟨e,he⟩ := h.pair k l hk hl hw hkl
  refine ⟨e,he.listed,he.base,he.span,?_,?_,fun t ht => he.right t ht.1 ht.2,
    fun t ht => he.left t ht.1 ht.2⟩
  · rcases he.out with h₁|⟨B,hB,hc⟩
    · exact Or.inl h₁
    have hu := jumpLoss_le (miss_strict (excess_near hz.1).1.2) (sub_nonneg.mpr hw) hm
    exact Or.inr ⟨B,hB,(hc z hz).trans (add_le_add hu le_rfl)⟩
  · rcases he.entry with h₁|⟨B,hB,hc⟩
    · exact Or.inl h₁
    have hp := miss_strict (excess_near hz'.1).1.2
    have hu := jumpLoss_le (e := -miss a z') (fun i => by simpa using hp i) (sub_nonneg.mpr hw) hm
    rw [← jumpLoss_flip, neg_sub] at hu
    exact Or.inr ⟨B,hB,(hc z' hz').trans (add_le_add hu le_rfl)⟩

theorem Fits.bound (h : Fits s a T b D L v) (hs : Verified s)
    (ha : dot a a = 1) (h₀ : ∀ i, 0 ≤ a i) (ht : 0 < T) (hb : 0 < b) (hd : 0 < D)
    (hb₀ : s.b₀ ≤ b) :
    (∫ z in excessSet a T b D L, excessAt a T b L z) ≤ kappa*s.budget := by
  classical
  have hf := hit_finite (T := T) (L := L) h₀ hb hd
  let V := hf.toFinset
  have hv (k) : k ∈ V ↔ Hit a T b D L k := hf.mem_toFinset
  have hw (k) : ∃ z, k ∈ V → z ∈ part a T b D L k := by
    by_cases hk : k ∈ V
    · obtain ⟨z,hz⟩ := (hv k).mp hk
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hk h).elim⟩
  choose sample hw' using hw
  let p := fun k => point a T b D L v k (sample k)
  have ho : Ordered s b p V := by
    refine ⟨fun k hk => h.valid ha (hw' k hk), ?_,
      fun k hk l hl hkl => h.faces h₀ (hw' k hk) (hw' l hl) hkl, ?_⟩
    · intro k hk l hl he
      exact le_antisymm (Hit.ordered h₀ ((hv _).mp hk) ((hv _).mp hl) he.le)
        (Hit.ordered h₀ ((hv _).mp hl) ((hv _).mp hk) he.ge)
    · intro i hi j hj k hk hij hjk
      have h₁ := (hv _).mp hi
      have h₂ := (hv _).mp hj
      have h₃ := (hv _).mp hk
      exact h.guard i k h₁ h₃ (hij.trans hjk) (mass_two_steps h₀ h₁ h₂ h₃ hij hjk)
  rw [split_cells ht hb hd hv]
  exact mul_le_mul_of_nonneg_left (ho.bound hs hb₀) kappa_pos.le

/-- The ordered replay's unconditional implication once a box is certified. -/
theorem select_of_potential {rows : List ContactRow} (hs : Verified s)
    (ha : dot a a = 1) (h₀ : ∀ i, 0 ≤ a i) (ht : 0 < T) (hb : 0 < b) (hd : 0 < D)
    (hb₀ : s.b₀ ≤ b) (hc : kappa*s.budget ≤ credit a T b D L)
    (hv : ¬ Contact rows a → ∃ v, Fits s a T b D L v) : Selects rows a := by
  refine select_of_excess ht hb hd hc fun hn => ?_
  obtain ⟨v,h⟩ := hv hn
  exact h.bound hs ha h₀ ht hb hd hb₀

end
end Halfspace.Two.Sel.Path
