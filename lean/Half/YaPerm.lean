import Half.FlatTools

/-! # Uniformity of a permuted string on the slice -/

namespace Halfspace.Y
open Finset
variable {n : ℕ}

@[simp] lemma permSlice_apply (e : Equiv.Perm (Fin n)) (x : Slice n) (i : Fin n) :
    (permSlice e x).val i = x.val (e i) := rfl

lemma perm_transitive (x y : Slice n) : ∃ e, permSlice e x = y := by
  let X : Fin n → Prop := fun i => x.val i = true
  let Y : Fin n → Prop := fun i => y.val i = true
  have h : Fintype.card {i // Y i} = Fintype.card {i // X i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact y.property.trans x.property.symm
  have h' : Fintype.card {i // ¬Y i} = Fintype.card {i // ¬X i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]
  let e := Fintype.equivOfCardEq h
  let e' := Fintype.equivOfCardEq h'
  let g := (Equiv.sumCompl Y).symm.trans ((Equiv.sumCongr e e').trans (Equiv.sumCompl X))
  refine ⟨g, Subtype.ext (funext fun i => ?_)⟩
  obtain ⟨z, rfl⟩ := (Equiv.sumCompl Y).surjective i
  rw [permSlice_apply, show g ((Equiv.sumCompl Y) z) = (Equiv.sumCompl X) (Equiv.sumCongr e e' z)
    by simp [g]]
  cases z with
  | inl j => exact (e j).property.trans j.property.symm
  | inr j =>
    change x.val (e' j).val = y.val j.val
    have h1 : x.val (e' j).val ≠ true := (e' j).property
    have h2 : y.val j.val ≠ true := j.property
    simp at h1 h2
    rw [h1, h2]

lemma perm_mean (F : Slice n → ℝ) (x : Slice n) :
    (∑ σ : Equiv.Perm (Fin n), F (permSlice σ x)) / Fintype.card (Equiv.Perm (Fin n)) =
    (∑ y, F y) / Fintype.card (Slice n) := by
  have he (y : Slice n) : ∑ σ : Equiv.Perm (Fin n), F (permSlice σ y) =
      ∑ σ : Equiv.Perm (Fin n), F (permSlice σ x) := by
    obtain ⟨e, rfl⟩ := perm_transitive x y
    exact Equiv.sum_comp (Equiv.mulLeft e) (fun σ => F (permSlice σ x))
  have hh : ∑ y : Slice n, ∑ σ : Equiv.Perm (Fin n), F (permSlice σ y) =
      ∑ σ : Equiv.Perm (Fin n), ∑ y, F y := by
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => Equiv.sum_comp (permSlice σ) F
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at hh
  rw [div_eq_div_iff (by positivity) (slice_pos n).ne']
  linarith

end Halfspace.Y
