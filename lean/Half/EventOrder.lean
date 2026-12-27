import Half.EventProof
import Half.ListBatch

/-! # Transport the ordered certificate to signed contact rows -/
namespace Halfspace.Two.Event
open Real Finset G
variable {i j k n q : ℕ}

def weights (i j k q : ℕ) : Fin (i+j+k+q) → ℕ :=
  Fin.append (Fin.append (Fin.append (fun _ : Fin i => 1) (fun _ : Fin j => 2))
    (fun _ : Fin k => 3)) (fun _ => 0)

lemma weights_real : (fun l => (weights i j k q l : ℝ)) = Plan.H i j k q := by
  funext l
  unfold weights Plan.H grp cat
  refine Fin.addCases ?_ ?_ l
  · intro a; rw [Fin.append_left,Fin.append_left]
    refine Fin.addCases ?_ ?_ a
    · intro b; rw [Fin.append_left,Fin.append_left]
      refine Fin.addCases ?_ ?_ b <;> intro u <;> simp
    · intro b; simp
  · intro a; simp

lemma reorder {K : Fin n → ℤ} (h : Matches K ⟨i,j,k,0,0,700⟩) :
    ∃ (q : ℕ) (e : Fin (i+j+k+q) ≃ Fin n),
      (fun l => vec (Test.block (fun m => (K m).natAbs)) (e l)) = Plan.H i j k q := by
  let w := fun l => (K l).natAbs
  let q := #{l | w l = 0}
  have hh := Test.matches_row h
  change Test.Matches w _ at hh
  unfold Test.Matches Test.rowGroups at hh
  rw [Test.expand_filter] at hh
  have ha (a : ℕ) : Fintype.card {l // weights i j k q l = a} = Fintype.card {l // w l = a} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hl : #{l | weights i j k q l = a} =
        (if 1 = a then i else 0) + (if 2 = a then j else 0) +
        (if 3 = a then k else 0) + (if 0 = a then q else 0) := by
      rw [show #{l | weights i j k q l = a} = (∑ l, if weights i j k q l = a then 1 else 0) by simp [sum_boole]]
      unfold weights
      rw [Fin.sum_univ_add,Fin.sum_univ_add,Fin.sum_univ_add]
      simp only [Fin.append_left,Fin.append_right,sum_const,card_univ,Fintype.card_fin,
        smul_eq_mul,mul_ite,mul_one,mul_zero]
    rw [hl]
    by_cases hz : a = 0
    · subst a; simp [q]
    have hs := Test.count_active w a
    rw [hh,ite_eq_right hz] at hs
    rw [← hs]
    simp [Test.expand,List.count_replicate,Ne.symm hz,add_assoc]
  let e := fun a => Fintype.equivOfCardEq (ha a)
  refine ⟨q,Equiv.ofFiberEquiv e,?_⟩
  rw [← weights_real]
  funext l
  simp only [vec,Test.block,Int.cast_natCast]
  exact congrArg Nat.cast (Equiv.ofFiberEquiv_map e l)

lemma transport (e : Fin i ≃ Fin j) (a : Fin j → ℝ) :
    W (a ∘ e) = W a ∧ (Strict a → Strict (a ∘ e)) := by
  let T := Equiv.arrowCongr e (Equiv.refl Bool)
  have ht (x : Cube i) (l : Fin i) : T x (e l) = x l := by simp [T]
  have he (x : Cube i) : lin (a ∘ e) x = lin a (T x) := by
    rw [lin,lin,← Equiv.sum_comp e (fun l => a l * sg (T x l))]
    simp only [ht,Function.comp_apply]
  constructor
  · unfold W Ex
    conv => rhs; rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun l _ => ?_
    rw [← Equiv.sum_comp T (fun x => Real.sign (lin a x)*sg (x (e l)))]
    have h : i = j := by simpa using Fintype.card_congr e
    simp only [he,ht]
    rw [show (2:ℝ)^i = 2^j by rw [h]]
  · intro hf x
    rw [he]
    exact hf _

theorem row {p : Plan} (hp : p.check i j k = true) :
    Test.RowStable ⟨i,j,k,0,0,700⟩ := by
  intro n K hk
  obtain ⟨q,e,he⟩ := reorder hk
  apply Test.reflect_stable
  intro v _ hv hf
  have h : dot (v ∘ e) (v ∘ e) ≤ 0.7^2 := by
    rw [show dot (v ∘ e) (v ∘ e) = dot v v from Equiv.sum_comp e (fun l => v l * v l)]
    norm_num at hv ⊢
    exact hv
  obtain ⟨hW,hs⟩ := transport e (vec (Test.block fun l => (K l).natAbs) + v)
  have hf' := hs hf
  have hsum : (vec (Test.block fun l => (K l).natAbs) + v) ∘ e =
      Plan.H i j k q + v ∘ e := by rw [← he]; rfl
  rw [hsum] at hf' hW
  rw [← hW]
  exact Plan.stable_ordered hp h hf'

end Halfspace.Two.Event
