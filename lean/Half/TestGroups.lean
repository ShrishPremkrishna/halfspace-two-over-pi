import Half.TestBatch

/-! # Passing between grouped and labelled signs

A profile is a multiset identity on the positive part of the vector.
The order of the groups, splitting a group, and the number and positions
of the free signs do not matter. -/
namespace Halfspace.Two.Test
open Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups}

def expand (g : Groups) : List ℕ := g.flatMap fun p => List.replicate p.2 p.1

def active (w : Fin n → ℕ) := univ.filter fun i => w i ≠ 0

def Matches (w : Fin n → ℕ) (g : Groups) : Prop :=
  (active w).val.map w = (expand g : Multiset ℕ)

@[to_additive groupSum]
def groupProd {M : Type} [CommMonoid M] (g : Groups) (f : ℕ → M) :=
  (g.map fun p => f p.1 ^ p.2).prod

@[to_additive]
lemma expand_prod {M : Type} [CommMonoid M] (f : ℕ → M) :
    ((expand g).map f).prod = groupProd g f := by
  induction g with
  | nil => simp [expand, groupProd]
  | cons p g ih =>
    rw [show expand (p :: g) = List.replicate p.2 p.1 ++ expand g by simp [expand],
      List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, ih]
    rfl

@[to_additive]
lemma Matches.prod (h : Matches w g) {M : Type} [CommMonoid M] (f : ℕ → M) :
    (∏ i ∈ active w, f (w i)) = groupProd g f := by
  rw [← expand_prod, Finset.prod]
  change (Multiset.map (f ∘ w) _).prod = _
  unfold Matches at h
  rw [← Multiset.map_map, h]
  rfl

lemma Matches.card (h : Matches w g) : (active w).card = Test.size g := by
  simpa [groupSum, Test.size] using h.sum (fun _ => (1 : ℕ))

lemma Matches.sum_all (h : Matches w g) {M : Type} [AddCommMonoid M]
    (f : ℕ → M) (h0 : f 0 = 0) : (∑ i, f (w i)) = groupSum g f := by
  rw [← h.sum, active, sum_filter]
  exact sum_congr rfl fun i _ => by by_cases hi : w i = 0 <;> simp [hi, h0]

lemma Matches.total (h : Matches w g) : ∑ i, w i = Test.total g := by
  simpa [groupSum, Test.total, mul_comm] using h.sum_all (fun a => a) rfl

def base (g : Groups) := 2 ^ (size g + 2)
def center (g : Groups) := total g / 2
def ordinary (g : Groups) := packed (base g) g
def count (g : Groups) := digit (base g) (center g) (ordinary g)

lemma base_lt (m : ℕ) : 2 * 2^m < (2:ℕ)^(m+2)-1 := by
  rw [pow_add]
  have : 0 < (2:ℕ)^m := by positivity
  omega

def flagged (l : List (Fin n)) (i : Fin n) : Bool := decide (i ∈ l)

def changeMarks (B P : ℕ) : List ℕ → ℕ
  | [] => P
  | a :: l => markOne B (changeMarks B P l) a

lemma marked_cons {B : ℕ} {l : List (Fin n)} {i : Fin n} (hi : i ∉ l) :
    marked B w (flagged (i::l)) = markOne B (marked B w (flagged l)) (w i) := by
  unfold marked markOne
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j =>
    if flagged l j then B ^ w j - 1 else B ^ w j + 1) (mem_univ i)]
  simp only [flagged, decide_eq_true_eq, List.mem_cons, true_or, ite_true, ite_eq_right hi,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  rw [mul_comm]
  exact congrArg (· * _) (prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1])

lemma marked_list {B : ℕ} {l : List (Fin n)} (hl : l.Nodup) :
    marked B w (flagged l) = changeMarks B (pack B w) (l.map w) := by
  induction l with
  | nil => simp [marked, pack, flagged, changeMarks]
  | cons i l ih =>
    rw [marked_cons (List.nodup_cons.mp hl).1, ih (List.nodup_cons.mp hl).2]
    rfl

lemma chi_list {l : List (Fin n)} (hl : l.Nodup) (x : Cube n) :
    chi (flagged l) x = (l.map fun i => sg (x i)).prod := by
  simp only [chi, flagged, decide_eq_true_eq, ← prod_filter]
  rw [show (univ.filter fun i => i ∈ l) = l.toFinset by ext; simp]
  rw [Finset.prod, List.toFinset_val, hl.dedup]
  rfl

/-- Split off the zero coordinates once, before choosing the base. -/
lemma Matches.split (h : Matches w g) :
    ∃ (q : ℕ) (e : Fin (size g) ⊕ Fin q ≃ Fin n),
      (∀ i, w (e (.inl i)) ≠ 0) ∧ (∀ j, w (e (.inr j)) = 0) ∧
      pack (base g) (fun i => w (e (.inl i))) = ordinary g := by
  let A := fun i => i ∈ active w
  let a := (Fintype.equivFinOfCardEq (α := {i // A i})
    (show Fintype.card {i // A i} = size g by simpa [A] using h.card)).symm
  let b := (Fintype.equivFin {i // ¬ A i}).symm
  let e := (Equiv.sumCongr a b).trans (Equiv.sumCompl A)
  refine ⟨_, e, fun i => ?_, fun j => ?_, ?_⟩
  · exact (mem_filter.mp (a i).property).2
  · have hj := (b j).property
    change w (b j).val = 0
    simpa [A, active] using hj
  · have hp := h.prod (fun t => base g ^ t + 1)
    rw [prod_subtype (p := A) (active w) (fun _ => Iff.rfl),
      ← Equiv.prod_comp a] at hp
    exact hp

end Halfspace.Two.Test
