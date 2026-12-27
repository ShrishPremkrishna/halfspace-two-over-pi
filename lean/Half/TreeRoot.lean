import Half.TreeBox
import Half.SelSigns
import Half.Permutations

/-! # Sorting and the root of the concentrated tree -/
namespace Halfspace.Two.Trees
open Finset Real
open Halfspace.G (entry shuffle shuffled_lin)
noncomputable section

variable {n : ℕ} {a : Fin n → ℝ} {rows : List ContactRow}

lemma permute_contact (σ : Equiv.Perm (Fin n)) (h : Contact rows a) :
    Contact rows (fun i => a (σ i)) := by
  obtain ⟨k,r,hk⟩ := h
  let l := fun i => k (σ i)
  have hm : mass l = mass k := Equiv.sum_comp σ (fun i => vec k i * vec k i)
  have hd : dot (fun i => a (σ i)) (vec l) = dot a (vec k) :=
    Equiv.sum_comp σ (fun i => a i * vec k i)
  have hf : (∑ i, vec l i ^ 4) = ∑ i, vec k i ^ 4 :=
    Equiv.sum_comp σ (fun i => vec k i ^ 4)
  have hn (j : ℕ) : multiplicity l j = multiplicity k j := by
    have he := Equiv.sum_comp σ (fun i => if (k i).natAbs = j then 1 else (0 : ℕ))
    simpa only [multiplicity,l,sum_boole,Nat.cast_id] using he
  refine ⟨l,r,?_,?_,hk.nonneg,?_,?_,?_⟩
  · rw [hm]; exact hk.pos
  · rw [show (∑ i, l i) = ∑ i, k i from Equiv.sum_comp σ k]; exact hk.parity
  · rcases hk.listed with h | h | ⟨row,hr,hg,ht⟩
    · exact Or.inl ⟨fun i => h.1 (σ i),h.2⟩
    · right; left; simpa only [ratio,hm,hf] using h
    · right; right
      refine ⟨row,hr,⟨fun i => hg.1 (σ i),?_⟩,ht⟩
      simpa only [hn] using hg.2
  · rw [hd]; exact hk.forward
  · rw [hm,hd]; exact hk.cap

lemma permute_moment (σ : Equiv.Perm (Fin n)) :
    F (fun i => a (σ i)) = F a := by
  rw [F,F,← Ex_equiv (shuffle σ) (fun x => |lin a x|)]
  simp only [shuffled_lin]

def Root : Prop := Safe [(33000,80000)] 80000

def HighRoot : Prop := Safe [(55000,80000)] 80000 false

lemma Bad.root {x : ℕ} {cut : Bool} (ha : Bad a) (hu : ∀ i, a i ≤ 0.80)
    (hb : cut = true → (0.33 : ℝ)^2 ≤ ∑ i, a i^4) (hh : ∃ i, coord x ≤ a i)
    (h : Safe [(x,80000)] 80000 cut) : False := by
  obtain ⟨i,hi⟩ := hh
  have hn := i.isLt
  have he : entry a i = a i := by simp [entry]
  have hu' (j : ℕ) : entry a j ≤ coord 80000 := by
    rw [entry]; split
    · exact (hu _).trans (by norm_num [coord,Q])
    · exact coord_nn _
  refine h a ha hb (by simp; omega) ⟨?_,hu' 0,fun j _ => hu' j⟩
  exact hi.trans (he.ge.trans (entry_anti ha (Nat.zero_le _)))

lemma selects_of_root {x : ℕ} {cut : Bool} (h : Safe [(x,80000)] 80000 cut)
    (ha : dot a a = 1) (hb : cut = true → (0.33 : ℝ)^2 ≤ ∑ i, a i^4)
    (hh : ∃ i, coord x ≤ |a i|) (hu : ∀ i, |a i| ≤ 0.80) :
    Selects upperContacts a := by
  apply Sel.selects_signs
  intro hf
  let v := fun i => |a i|
  let σ := Tuple.sortDesc v
  let b := fun i => v (σ i)
  have he : dot b b = dot a a := by
    rw [dot_self_eq,dot_self_eq,show (∑ i, b i ^ 2) = ∑ i, v i ^ 2 from
      Equiv.sum_comp σ (fun i => v i ^ 2)]
    simp [v]
  have he' : (∑ i, b i ^ 4) = ∑ i, a i ^ 4 := by
    rw [show (∑ i, b i ^ 4) = ∑ i, v i ^ 4 from Equiv.sum_comp σ (fun i => v i ^ 4)]
    simp only [v,Even.pow_abs (by decide : Even 4)]
  by_contra hc
  have hm : ¬ Contact upperContacts b := by
    intro ht
    exact hc (by simpa [b,v] using permute_contact σ.symm ht)
  have bad : Bad b := ⟨Tuple.antitone_sortDesc v,fun i => abs_nonneg _,he.trans ha,
    (permute_moment σ).trans_lt hf,hm⟩
  obtain ⟨i,hi⟩ := hh
  exact bad.root (fun j => hu (σ j)) (fun hg => (hb hg).trans_eq he'.symm)
    ⟨σ.symm i,by simpa [b,v] using hi⟩ h

theorem Root.selects (h : Root) (ha : dot a a = 1)
    (hb : (0.33 : ℝ)^2 ≤ ∑ i, a i ^ 4) (hu : ∀ i, |a i| ≤ 0.80) :
    Selects upperContacts a := by
  apply selects_of_root h ha (fun _ => hb) _ hu
  have he : dot (fun i => |a i|) (fun i => |a i|) = 1 := by
    simpa only [dot_self_eq,sq_abs] using ha
  obtain ⟨i,hi,_,_,hm⟩ := Sel.max_moments he (fun _ => abs_nonneg _)
  simp only [Sel.beta,Even.pow_abs (by decide : Even 4)] at hm
  exact ⟨i,(show coord 33000 ≤ 0.33 by norm_num [coord,Q]).trans (by nlinarith)⟩

theorem HighRoot.selects (h : HighRoot) (ha : dot a a = 1)
    (hh : ∃ i, 0.55 ≤ |a i|) (hu : ∀ i, |a i| ≤ 0.80) :
    Selects upperContacts a := by
  obtain ⟨i,hi⟩ := hh
  exact selects_of_root h ha (by simp)
    ⟨i,(show coord 55000 ≤ 0.55 by norm_num [coord,Q]).trans hi⟩ hu

theorem root_of_parts (lo : Safe [(33000,55000)] 55000) (hi : HighRoot) : Root := by
  apply join_safe (xs := [(33000,80000)]) (t := 80000) 1 55000 (by decide) lo
  intro n a ha _ hn hs
  exact hi a ha (by simp) hn hs

end
end Halfspace.Two.Trees
