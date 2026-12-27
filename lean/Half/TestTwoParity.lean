import Half.TestZero
import Half.TestRatioPlan
import Half.NullSwitch

/-! # The sign relation of two odd entries on all ties -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b : Fin n → ℝ} {i j : Fin n}

structure OddPair (k : Fin n → ℤ) (b : Fin n → ℝ) extends PairData b where
  odd_i : k i%2 = 1
  odd_j : k j%2 = 1
  others : ∀ l, l ≠ i → l ≠ j → k l%2 = 0
  cancel : ∀ x, lin (vec k) x = 0 → lin b x = 0
  tie : ∃ x, lin (vec k) x = 0

lemma tie_bit (hij : i ≠ j) (hi : k i%2 = 1) (hj : k j%2 = 1)
    (hl : ∀ l, l ≠ i → l ≠ j → k l%2 = 0)
    (x : Cube n) (hx : lin (vec k) x = 0) :
    (∑ i, halfBlock k i)%2 = if x i = x j then 1 else 0 := by
  have hv : vec k = (2:ℝ) • vec (halfBlock k) +
      (fun l => (if l = i then (1:ℝ) else 0)+(if l = j then (1:ℝ) else 0)) := by
    funext l
    have he : k l = 2*halfBlock k l+(if l = i then 1 else 0)+(if l = j then 1 else 0) := by
      unfold halfBlock
      by_cases ha : l = i
      · subst l; split_ifs <;> omega
      by_cases hb : l = j
      · subst l; split_ifs <;> omega
      have hm := hl l ha hb
      rw [ite_eq_right ha,ite_eq_right hb]; omega
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← add_assoc]
    unfold vec
    exact_mod_cast he
  rw [hv,lin_add,lin_smul] at hx
  have hh : lin (fun l => (if l = i then (1:ℝ) else 0)+(if l = j then (1:ℝ) else 0)) x =
      sg (x i)+sg (x j) := by simp [lin,add_mul,sum_add_distrib]
  obtain ⟨m,hm⟩ := signed_parity (halfBlock k) x
  rw [hh,hm] at hx
  generalize (∑ i, halfBlock k i) = z at hx ⊢
  generalize x i = a at hx ⊢
  generalize x j = d at hx ⊢
  cases a <;> cases d <;> norm_num [sg] at hx ⊢ <;> norm_cast at hx <;> omega

lemma choose_odd_pair (hq : odds k = 2) (ht : ∃ x, lin (vec k) x = 0) :
    ∃ b, Nonempty (OddPair k b) := by
  obtain ⟨i,j,hij,hs⟩ := card_eq_two.mp
    (show (univ.filter fun l => k l%2 = 1).card = 2 from hq)
  have h (l) : k l%2 = 1 ↔ l = i ∨ l = j := by
    simpa using (show l ∈ univ.filter (fun l => k l%2 = 1) ↔ l ∈ ({i,j} : Finset _) by rw [hs])
  have hi := (h i).mpr (.inl rfl)
  have hj := (h j).mpr (.inr rfl)
  have hl (l) (h₁ : l ≠ i) (h₂ : l ≠ j) : k l%2 = 0 := by
    have := h l
    omega
  let t : ℤ := if (∑ i, halfBlock k i)%2 = 1 then -1 else 1
  let b : Fin n → ℝ := fun l => (if l = i then 1 else 0)+(if l = j then t else 0)
  let hb : PairData b := ⟨i,j,1,t,hij,.inl rfl,by unfold t; split <;> simp,
    by simp [b]⟩
  refine ⟨b,⟨⟨hb,hi,hj,hl,?_,ht⟩⟩⟩
  intro x hx
  have he : lin b x = sg (x i)+t*sg (x j) := by simp [b,lin,add_mul,sum_add_distrib]
  rw [he]
  unfold t
  rw [tie_bit hij hi hj hl x hx]
  cases x i <;> cases x j <;> norm_num [sg]

namespace OddPair
variable (a : OddPair k b)
include a

lemma pair : IsPair b :=
  ⟨a.i,a.j,a.s,a.t,a.ne,by rcases a.left with h|h <;> simp [h],
    by rcases a.right with h|h <;> simp [h],a.eq⟩

lemma merged_even : odds (a.merge k) = 0 := by
  unfold odds
  apply card_eq_zero.mpr
  ext l
  simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
  by_cases hi : l = a.i
  · subst l
    have hu := a.odd_i
    have hv := a.odd_j
    rcases a.left with hl|hl <;> rcases a.right with hr|hr <;>
      simp [PairData.merge,a.ne,hl,hr] <;> omega
  by_cases hj : l = a.j
  · subst l
    rcases a.right with hr|hr <;> simp [PairData.merge,a.ne.symm,hr]
  simp [PairData.merge,hi,hj,a.others _ hi hj]

lemma merged_form : EvenForm (halfBlock (a.merge k)) := by
  obtain ⟨x,hx⟩ := a.tie
  apply even_of_total
  apply total_of_tie (x := x)
  have he : lin (vec (a.merge k)) x = 0 := by
    rw [a.vec_merge,a.on_zero (a.cancel x hx),hx]
  rw [half_vec a.merged_even,lin_smul] at he
  linarith

end OddPair
end
end Halfspace.Two.Test
