import Half.ListPair

/-! # Choosing a pair by its labels and updating the profile -/
namespace Halfspace.Two.Test
open Finset
variable {n : ℕ} {w : Fin n → ℕ} {g m : Groups} {I J Z : ℕ} {s : ℤ}
  {restLabels : List ℕ}

private lemma choose_labels (hw : Matches w g)
    (hp : (expand g).Perm (I :: J :: restLabels)) :
    ∃ i j, i ≠ j ∧ w i = I ∧ w j = J := by
  have h : (active w).val.map w = (I :: J :: restLabels : List ℕ) :=
    Eq.trans hw (Multiset.coe_eq_coe.mpr hp)
  have hi : I ∈ (active w).val.map w := by rw [h]; simp
  obtain ⟨i,hi1,rfl⟩ := Multiset.mem_map.mp hi
  have hh : ((active w).erase i).val.map w = (J :: restLabels : List ℕ) := by
    have he := Finset.insert_erase (show i ∈ active w from hi1)
    have hh' := congrArg (fun t : Finset (Fin n) => t.val.map w) he
    simp only [Finset.insert_val_of_notMem (Finset.notMem_erase _ _),Multiset.map_cons,h] at hh'
    rw [← Multiset.cons_inj_right (w i)]
    exact hh'
  have hj : J ∈ ((active w).erase i).val.map w := by rw [hh]; simp
  obtain ⟨j,hj,hj'⟩ := Multiset.mem_map.mp hj
  exact ⟨i,j,(mem_erase.mp (show j ∈ (active w).erase i from hj)).1.symm,rfl,hj'⟩

lemma update_labels (hw : Matches w g) (hp : (expand g).Perm (I::J::restLabels))
    (hm : (expand m).Perm (if Z = 0 then restLabels else Z::restLabels))
    {i j : Fin n} (hne : i ≠ j) (hi : w i = I) (hj : w j = J) :
    Matches (fun a => if a = i then Z else if a = j then 0 else w a) m := by
  have h : (active w).val.map w = (I :: J :: restLabels : List ℕ) :=
    Eq.trans hw (Multiset.coe_eq_coe.mpr hp)
  have h₀ : (I::J::restLabels).count 0 = 0 := by
    have hh := congrArg (Multiset.count 0) h
    simpa [count_active] using hh.symm
  unfold Matches
  rw [Multiset.coe_eq_coe.mpr hm]
  ext t
  rw [count_active]
  by_cases ht : t = 0
  · subst t
    split_ifs <;> simp_all [List.count_cons]
  have hh := congrArg (Multiset.count t) h
  rw [count_active,ite_eq_right ht,Multiset.coe_count,List.count_cons,List.count_cons] at hh
  rw [ite_eq_right ht, Multiset.coe_count]
  let f := fun a : ℕ => if a = t then 1 else (0:ℕ)
  have hcount (u : Fin n → ℕ) :
      (univ.filter fun i => u i = t).card = ∑ a, f (u a) := by
    simp [f]
  rw [hcount] at hh ⊢
  have he (a : Fin n) :
      f (if a = i then Z else if a = j then 0 else w a) +
        (if a = i then f I else 0) + (if a = j then f J else 0) =
      f (w a) + (if a = i then f Z else 0) := by
    by_cases h₁ : a = i
    · subst a; simp [hi,hne,add_comm]
    by_cases h₂ : a = j
    · subst a; simp [hj,h₁,f,Ne.symm ht]
    simp [h₁,h₂]
  have hsum := sum_congr (s₁ := univ) rfl (fun a _ => he a)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hsum
  simp only [f,beq_iff_eq] at hh hsum ⊢
  by_cases hz : Z = 0
  · subst Z
    simp only [ite_true,Ne.symm ht,ite_false] at hsum ⊢
    omega
  · simp only [ite_eq_right hz,List.count_cons,beq_iff_eq]
    omega

theorem matching_merge (hw : Matches w g) (hp : (expand g).Perm (I::J::restLabels))
    (hm : (expand m).Perm (if Z = 0 then restLabels else Z::restLabels))
    (hs : s = 1 ∨ s = -1) (hz : (Z:ℤ) = I - J*s) :
    ∃ (b : Fin n → ℝ) (a : PairData b) (u : Fin n → ℕ),
      IsPair b ∧ w a.i = I ∧ w a.j = J ∧ a.s = 1 ∧ a.t = s ∧
      a.merge (block w) = block u ∧ Matches u m := by
  obtain ⟨i,j,hne,hi,hj⟩ := choose_labels hw hp
  let b := fun a : Fin n => (if a = i then (1:ℝ) else 0) + (if a = j then (s:ℝ) else 0)
  let a : PairData b := ⟨i,j,1,s,hne,.inl rfl,hs,by simp [b]⟩
  refine ⟨b,a,_,⟨i,j,1,s,hne,.inl rfl,by exact_mod_cast hs,rfl⟩,hi,hj,rfl,rfl,?_,
    update_labels hw hp hm hne hi hj⟩
  funext l
  by_cases hl : l = i
  · subst l; simp [PairData.merge,a,block,hne,hi,hj,hz]
  by_cases hl' : l = j
  · subst l; rcases hs with h|h <;> simp [PairData.merge,a,block,h,hl]
  simp [PairData.merge,a,block,hl,hl']

end Halfspace.Two.Test
