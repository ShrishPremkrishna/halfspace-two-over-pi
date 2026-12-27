import Half.SelState

/-! # The common-slope potential bounds the sum of all real half costs -/

namespace Halfspace.Two.Sel.Path
open Finset
noncomputable section
variable {ρ ι : Type*}

structure Ordered (s : Table ρ) (b : ℝ) (p : ι → Cell ρ) (V : Finset ι) : Prop where
  valid : ∀ i ∈ V, CellOK s b (p i)
  injective : ∀ i ∈ V, ∀ j ∈ V, (p i).center = (p j).center → i = j
  edges : ∀ i ∈ V, ∀ j ∈ V, (p i).center < (p j).center → ∃ e, Faces s b (p i) (p j) e
  distant : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, (p i).center < (p j).center →
    (p j).center < (p k).center → s.strong (p k).row →
      Beyond s.A (s.guardSteps (p i).row) ((p k).center-(p i).center)

variable {s : Table ρ} {b : ℝ} {p : ι → Cell ρ} {V : Finset ι}

lemma Ordered.least (h : Ordered s b p V) (S : Finset ι) (hS : S ⊆ V) (hne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, j ≠ i → (p i).center < (p j).center := by
  obtain ⟨i,hi,hm⟩ := exists_min_image S (fun i => (p i).center) hne
  exact ⟨i,hi,fun j hj hji => (hm j hj).lt_of_ne
    (fun he => hji (h.injective j (hS hj) i (hS hi) he.symm))⟩

/-- The left half at i has already been paid. Memory concerns only
strong cells strictly after i. -/
theorem Ordered.remainder (h : Ordered s b p V) (hs : Verified s) (hb : s.b₀ ≤ b)
    (S : Finset ι) (hS : S ⊆ V) (i : ι) (hi : i ∈ V)
    (hl : ∀ j ∈ S, (p i).center < (p j).center)
    (t k f : ℕ) (ht : ValidIndex s b (p i) t) (hk : k ≤ 4) (hf : f ≤ s.limit)
    (hi' : Incoming s (p i) k)
    (hg : ∀ j ∈ S, s.strong (p j).row → Beyond s.A f ((p j).center-(p i).center)) :
    (p i).right + ∑ j ∈ S, ((p j).left+(p j).right) ≤ s.V (p i).row t k f := by
  classical
  induction S using Finset.strongInductionOn generalizing i t k f with | _ S ih
  have hx := h.valid i hi
  have ht' := ht.le_last hs hx
  rcases S.eq_empty_or_nonempty with h₀|hne
  · rw [h₀, sum_empty, add_zero]
    exact (hx.right t ht).trans (hs.finish _ _ _ _ ht.1 ht' hk hf)
  obtain ⟨j,hj,hmin⟩ := h.least S hS hne
  have hj' := hS hj
  have hy := h.valid j hj'
  obtain ⟨e,he⟩ := h.edges i hi j hj' (hl j hj)
  obtain ⟨ha,hz⟩ := he.advance hs hb (hl j hj) hy ht hf (hg j hj)
  have h₁ := hs.move _ _ _ he.edge t f ht.1 ht' hf ha (hz.le_last hs hy)
  have h₂ := hs.mono _ _ k e.allow f ht.1 ht' (compatible hx hk hi' he.out)
    (hs.labels _ _ _ he.edge).2 hf
  have h₃ := he.right _ ht
  have h₄ := he.left _ hz
  have hj₀ (l : ι) (hl' : l ∈ S.erase j) : (p j).center < (p l).center :=
    hmin _ (mem_erase.mp hl').2 (mem_erase.mp hl').1
  have hg' (l : ι) (hl' : l ∈ S.erase j) (hw : s.strong (p l).row) :
      Beyond s.A (pass f (s.guardSteps (p i).row) e.span) ((p l).center-(p j).center) := by
    have hl'' := (mem_erase.mp hl').2
    have hd := h.distant i hi j hj' l (hS hl'') (hl j hj) (hj₀ l hl') hw
    have hu := beyond_pass hf (hs.guardBound _) (hg l hl'' hw) hd he.span
    rwa [sub_sub_sub_cancel_right] at hu
  have hv : pass f (s.guardSteps (p i).row) e.span ≤ s.limit :=
    (Nat.sub_le _ _).trans (max_le hf (hs.guardBound _))
  have h₅ := ih (S.erase j) (erase_ssubset hj) ((erase_subset _ _).trans hS)
    j hj' hj₀ _ _ _ hz (hs.labels _ _ _ he.edge).1 hv he.entry hg'
  rw [← add_sum_erase S (fun j => (p j).left+(p j).right) hj]
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem Ordered.bound (h : Ordered s b p V) (hs : Verified s) (hb : s.b₀ ≤ b) :
    ∑ j ∈ V, ((p j).left+(p j).right) ≤ s.budget := by
  classical
  rcases V.eq_empty_or_nonempty with h₀|hne
  · rw [h₀,sum_empty]; exact hs.empty
  obtain ⟨i,hi,hm⟩ := h.least V (by exact fun _ h => h) hne
  have hx := h.valid i hi
  have ht : ValidIndex s b (p i) (s.start (p i).row) := ⟨le_rfl,hx.start⟩
  have hu := h.remainder hs hb (V.erase i) (erase_subset _ _) i hi
    (fun _ hj => hm _ (mem_erase.mp hj).2 (mem_erase.mp hj).1) _ 0 0 ht
    (by decide) (Nat.zero_le _) (Or.inl rfl) (fun _ _ _ => Or.inl rfl)
  rw [← add_sum_erase V (fun j => (p j).left+(p j).right) hi, add_assoc]
  exact (add_le_add hx.left hu).trans (hs.first _ (ht.le_last hs hx))

end
end Halfspace.Two.Sel.Path
