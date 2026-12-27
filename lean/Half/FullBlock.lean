import Half.FullVisit

/-! # From a signed block to its multiplicity list -/
namespace Halfspace.Two.Test.Full
open Finset Real

/-- Sum of f over the weights of a multiplicity list. -/
def tally (f : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, m::ms => m*f a + tally f (a+1) ms

lemma tally_eq (f : ℕ → ℕ) (a : ℕ) (ms : List ℕ) :
    tally f a ms = groupSum (groupsOf a ms) f := by
  induction ms generalizing a with
  | nil => simp [tally,groupsOf,groupSum]
  | cons m ms ih =>
    rw [tally,ih,groupsOf]
    cases hb : Nat.beq m 0 with
    | true => simp [Nat.eq_of_beq_eq_true hb]
    | false => simp [groupSum]

lemma dOf_eq (a : ℕ) (ms : List ℕ) : dOf a ms = tally (fun x => x*x) a ms := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih => rw [dOf,tally,ih]; ring
lemma eOf_eq (a : ℕ) (ms : List ℕ) : eOf a ms = tally (fun x => x*x*(x*x-1)) a ms := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih => rw [eOf,tally,ih]; ring
lemma qOf_eq (a : ℕ) (ms : List ℕ) : qOf a ms = tally (fun x => x%2) a ms := by
  induction ms generalizing a with
  | nil => rfl
  | cons m ms ih => rw [qOf,tally,ih]; ring

lemma count_groups (a j : ℕ) (ms : List ℕ) :
    (expand (groupsOf a ms)).count j = tally (fun x => if x = j then 1 else 0) a ms := by
  rw [tally_eq,← expand_sum,List.count_eq_countP]
  induction expand (groupsOf a ms) with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,← ih,List.countP_cons]
    by_cases h : x = j <;> simp [h,add_comm]

lemma tally_at (a j : ℕ) (ms : List ℕ) :
    tally (fun x => if x = j then 1 else 0) a ms = if a ≤ j then ms.getD (j-a) 0 else 0 := by
  induction ms generalizing a with
  | nil => simp [tally]
  | cons m ms ih =>
    rw [tally,ih]
    rcases lt_trichotomy a j with h|h|h
    · rw [ite_eq_right h.ne,ite_eq_left (Nat.succ_le_of_lt h),ite_eq_left h.le,
        show j-a = (j-(a+1))+1 by omega]
      simp
    · subst h; simp
    · rw [ite_eq_right h.ne',ite_eq_right (by omega),ite_eq_right (by omega),mul_zero]

variable {n : ℕ} {k : Fin n → ℤ} {ms : List ℕ}

/-- The multiplicities of the weights 1 to 8. -/
def profile (k : Fin n → ℤ) : List ℕ := (List.range 8).map fun i => multiplicity k (i+1)

lemma profile_matches (h : ∀ i, (k i).natAbs ≤ 8) :
    Matches (fun i => (k i).natAbs) (groupsOf 1 (profile k)) := by
  unfold Matches
  ext j
  rw [count_active,Multiset.coe_count,count_groups]
  change (if j = 0 then 0 else multiplicity k j) = _
  rw [tally_at]
  by_cases hz : j = 0
  · subst j; rfl
  rw [ite_eq_right hz,ite_eq_left (by omega)]
  by_cases hj : j ≤ 8
  · unfold profile
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp [Nat.sub_add_cancel (show 1 ≤ j by omega)]
  · rw [List.getD_eq_default _ _ (by simp [profile]; omega)]
    unfold multiplicity
    apply card_eq_zero.mpr
    ext i
    simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    have := h i
    omega

abbrev Fitting (k : Fin n → ℤ) (ms : List ℕ) : Prop :=
  Matches (fun i => (k i).natAbs) (groupsOf 1 ms)

lemma Fitting.sum (h : Fitting k ms) (f : ℕ → ℕ) (h0 : f 0 = 0) :
    ∑ i, f (k i).natAbs = tally f 1 ms := by
  rw [tally_eq]
  exact h.sum_all f h0

lemma Fitting.mass (h : Fitting k ms) : Two.mass k = dOf 1 ms := by
  rw [dOf_eq,← h.sum _ (by simp),Two.mass,dot_self_eq]
  push_cast
  apply sum_congr rfl
  intro i _
  unfold vec
  rw [Nat.cast_natAbs,Int.cast_abs,← sq,sq_abs]

lemma Fitting.excess (h : Fitting k ms) :
    (∑ i, vec k i ^ 4) = (dOf 1 ms : ℝ) + eOf 1 ms := by
  rw [← h.mass,eOf_eq,← h.sum _ (by simp),Two.mass,dot_self_eq]
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ha : ((k i).natAbs : ℝ)^2 = vec k i ^ 2 := by
    unfold vec
    rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  by_cases hz : (k i).natAbs = 0
  · have : k i = 0 := Int.natAbs_eq_zero.mp hz
    simp [vec,this]
  · have h1 : 1 ≤ (k i).natAbs*(k i).natAbs := Nat.mul_pos (by omega) (by omega)
    rw [Nat.cast_sub h1]
    push_cast
    rw [← sq,ha]
    ring

lemma Fitting.odd (h : Fitting k ms) : odds k = qOf 1 ms := by
  rw [qOf_eq,← h.sum _ (by simp),odds,card_filter]
  apply sum_congr rfl
  intro i _
  split <;> omega

lemma Fitting.parity (h : Fitting k ms) : (∑ i, k i)%2 = ((dOf 1 ms : ℕ):ℤ)%2 := by
  rw [dOf_eq,← h.sum _ (by simp)]
  push_cast
  change _ ≡ _ [ZMOD 2]
  apply Int.ModEq.sum
  intro i _
  change _%2 = _%2
  rw [← sq,sq_abs,sq,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one (k i) with h|h <;> simp [h]

/-- The number of weights above b. -/
lemma Fitting.over (h : Fitting k ms) (b : ℕ) :
    (univ.filter fun i => b < (k i).natAbs).card = (ms.drop b).sum := by
  have ht (l : List ℕ) (a : ℕ) :
      tally (fun x => if b < x then 1 else 0) a l = (l.drop (b+1-a)).sum := by
    induction l generalizing a with
    | nil => simp [tally]
    | cons m l ih =>
      rw [tally,ih]
      by_cases hb : b < a
      · simp [hb,show b+1-a = 0 by omega,show b+1-(a+1) = 0 by omega]
      · rw [show b+1-a = (b+1-(a+1))+1 by omega]
        simp [hb]
  rw [card_filter,h.sum (fun x => if b < x then 1 else 0) (by simp),ht]
  simp

lemma Fitting.cap (h : Fitting k ms) {b : ℕ} (hb : (ms.drop b).sum = 0) (i : Fin n) :
    (k i).natAbs ≤ b := by
  by_contra! hn
  have hh := h.over b
  rw [hb,card_eq_zero] at hh
  have : i ∈ univ.filter fun i => b < (k i).natAbs := by simp [hn]
  rw [hh] at this
  exact notMem_empty _ this

lemma Fitting.exists_over (h : Fitting k ms) {b : ℕ} :
    0 < (ms.drop b).sum ↔ ∃ i, b < (k i).natAbs := by
  rw [← h.over b,card_pos]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i,(mem_filter.mp hi).2⟩
  · rintro ⟨i,hi⟩; exact ⟨i,by simp [hi]⟩

lemma Fitting.pair (h : Fitting k ms) (c : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (k i).natAbs + (k j).natAbs ≤ 2*c + tally (fun x => x-c) 1 ms := by
  rw [← h.sum (fun x => x-c) (by simp)]
  have hs := sum_le_sum_of_subset (f := fun i => (k i).natAbs-c) (subset_univ ({i,j} : Finset (Fin n)))
  rw [sum_pair hij] at hs
  omega

end Halfspace.Two.Test.Full
