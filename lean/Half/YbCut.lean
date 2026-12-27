import Half.YbMixed

/-! # Delete two opposite bits from a balanced slice -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {i j : Fin n}

def restSet (i j : Fin n) := (univ.erase i).erase j
abbrev Rest (i j : Fin n) := Fin (n-2) ≃ ↥(restSet i j)

lemma rest_mem {l : Fin n} : l ∈ restSet i j ↔ l ≠ j ∧ l ≠ i := by simp [restSet]
def restIndex (hij : i ≠ j) : Rest i j :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, restSet, card_erase_of_mem (by simp [hij.symm]),
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega)

def subVec {α : Type} (e : Rest i j) (f : Fin n → α) : Fin (n-2) → α := fun l => f (e l).val

lemma split_rest (hij : i ≠ j) (e : Rest i j) (f : Fin n → ℝ) :
    ∑ l, f l = f i + f j + ∑ l, f (e l).val := by
  have h : ∑ l, f (e l).val = ∑ l ∈ restSet i j, f l := by
    rw [Equiv.sum_comp e (fun l => f l.val)]
    exact sum_attach _ _
  rw [h, restSet, ← add_sum_erase _ f (mem_univ i),
    ← add_sum_erase (univ.erase i) f (by simp [hij.symm] : j ∈ univ.erase i), add_assoc]

lemma balanced_of_sum (x : Cube n) (h : ∑ i, sg (x i) = 0) :
    (univ.filter fun i => x i = true).card = n/2 := by
  have he := lin_one x
  simp only [lin, one_mul, h] at he
  have hh : 2 * (univ.filter fun i => x i = true).card = n := by
    exact_mod_cast (sub_eq_zero.mp he.symm)
  omega

def joined (i j : Fin n) (e : Rest i j) (z : Cube (n-2)) (s : Bool) : Cube n := fun l =>
  if hi : l = i then s else if hj : l = j then !s else z (e.symm ⟨l,rest_mem.mpr ⟨hj,hi⟩⟩)

lemma joined_rest (e : Rest i j) (z : Cube (n-2)) (s : Bool) (l : Fin (n-2)) :
    joined i j e z s (e l) = z l := by
  obtain ⟨hj,hi⟩ := rest_mem.mp (e l).property
  simp [joined,hi,hj]

lemma even_rest (he : Even n) : Even (n-2) := by rw [Nat.even_iff] at *; omega

def extendSlice (hij : i ≠ j) (he : Even n) (e : Rest i j) (z : Slice (n-2)) (s : Bool) : Slice n :=
  ⟨joined i j e z.val s, balanced_of_sum _ (by
    rw [split_rest hij e]
    simp only [joined_rest, slice_sum (even_rest he) z]
    simp [joined,hij.symm,sg_not])⟩

lemma extend_i (hij : i ≠ j) (he : Even n) (e : Rest i j) (z : Slice (n-2)) (s : Bool) :
    (extendSlice hij he e z s).val i = s := by simp [extendSlice, joined]
lemma extend_j (hij : i ≠ j) (he : Even n) (e : Rest i j) (z : Slice (n-2)) (s : Bool) :
    (extendSlice hij he e z s).val j = !s := by simp [extendSlice, joined,hij.symm]

lemma lin_extend (hij : i ≠ j) (he : Even n) (e : Rest i j) (z : Slice (n-2)) (s : Bool) (u : Fin n → ℝ) :
    lin u (extendSlice hij he e z s).val = (u i-u j)*sg s + lin (subVec e u) z.val := by
  rw [lin, split_rest hij e, extend_i, extend_j, sg_not]
  simp only [extendSlice, joined_rest, lin, subVec]; ring

lemma extend_sum (hij : i ≠ j) (he : Even n) (e : Rest i j) (f : Slice n → ℝ) :
    ∑ z : Slice (n-2), ∑ s : Bool, f (extendSlice hij he e z s) =
      ∑ x : Slice n, f x * (if x.val i ≠ x.val j then 1 else 0) := by
  simp only [mul_ite, mul_one,mul_zero, ← sum_filter, ← Fintype.sum_prod_type']
  refine sum_bij (fun z _ => extendSlice hij he e z.1 z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z _
    simp [extend_i,extend_j]
  · rintro ⟨x,s⟩ _ ⟨y,t⟩ _ h
    change extendSlice hij he e x s = extendSlice hij he e y t at h
    have h' (l : Fin n) := congrArg (fun z : Slice n => z.val l) h
    have hs : s = t := by simpa only [extend_i] using h' i
    have hx : x = y := by
      apply Subtype.ext; funext l
      simpa only [extendSlice, joined_rest] using h' (e l)
    rw [hx, hs]
  · intro x hx
    have hh := (mem_filter.mp hx).2
    have hs : (!x.val i) = x.val j := by grind
    have hz : ∑ l, sg (subVec e x.val l) = 0 := by
      have h := slice_sum he x
      rw [split_rest hij e, ← hs, sg_not] at h
      unfold subVec; linarith
    refine ⟨(⟨subVec e x.val,balanced_of_sum _ hz⟩,x.val i), mem_univ _, ?_⟩
    apply Subtype.ext; funext l
    by_cases hi : l = i
    · subst l; exact extend_i _ _ _ _ _
    by_cases hj : l = j
    · subst l; exact (extend_j _ _ _ _ _).trans hs
    obtain ⟨m,hm⟩ := e.surjective ⟨l,rest_mem.mpr ⟨hj,hi⟩⟩
    have hl : (e m).val = l := congrArg Subtype.val hm
    rw [← hl]
    exact joined_rest _ _ _ _

end
end Halfspace.Y
