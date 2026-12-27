import Half.TestLightRow

/-! # Integer aggregates for an original or merged block

An aggregate acts on functions vanishing at zero. This makes a pair
merge a three-term update even if one or both labels were free.
-/
namespace Halfspace.Two.Test
open Real Finset
variable {n : ℕ} {k : Fin n → ℤ} {w : Fin n → ℕ} {G : Groups} {b : Fin n → ℝ}

abbrev Aggregate := (ℕ → ℤ) → ℤ
def aggregate (G : Groups) : Aggregate := groupSum G
def adjust (A : Aggregate) (x y z : ℕ) : Aggregate := fun f => A f - f x - f y + f z

def Represents (A : Aggregate) (k : Fin n → ℤ) : Prop :=
  ∀ f, f 0 = 0 → A f = ∑ i, f (k i).natAbs

lemma original_rep (hw : Matches w G) : Represents (aggregate G) (block w) := by
  intro f h
  simpa [aggregate,block] using (hw.sum_all f h).symm

lemma merge_rep (hw : Matches w G) (q : PairData b) :
    Represents (adjust (aggregate G) (w q.i) (w q.j) (q.merge (block w) q.i).natAbs)
      (q.merge (block w)) := by
  intro f hf
  have h (i : Fin n) :
      f (q.merge (block w) i).natAbs = f (w i) - (if i = q.i then f (w q.i) else 0) -
        (if i = q.j then f (w q.j) else 0) +
        (if i = q.i then f (q.merge (block w) q.i).natAbs else 0) := by
    by_cases hi : i = q.i
    · subst i; simp [q.ne]
    by_cases hj : i = q.j
    · subst i
      rcases q.right with ht|ht <;> simp [PairData.merge,hi,ht,hf]
    simp [PairData.merge,hi,hj,block]
  rw [sum_congr rfl (fun i _ => h i)]
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    adjust,aggregate,hw.sum_all f hf]

def secondSum (A : Aggregate) := A fun x => (x:ℤ)^2
def fourthSum (A : Aggregate) := A fun x => (x:ℤ)^4
def onesSum (A : Aggregate) := A fun x => if x = 1 then 1 else 0
def overSum (A : Aggregate) (m : ℤ) := A fun x => max 0 ((x:ℤ)-m)
def chargeSum (A : Aggregate) (m : ℤ) := A fun x => max 0 (3*(x:ℤ)-m)

namespace Represents
variable {A : Aggregate}

lemma squares (h : Represents A k) : (secondSum A : ℝ) = mass k := by
  rw [secondSum,h _ (by simp),mass,dot_self_eq]
  simp [vec]

lemma fourths (h : Represents A k) : (fourthSum A : ℝ) = ∑ i, vec k i ^ 4 := by
  rw [fourthSum,h _ (by simp)]
  simp [vec,(show Even (4:ℕ) by decide).pow_abs]

lemma ones (h : Represents A k) : (onesSum A : ℝ) =
    ((univ.filter fun i => (k i).natAbs = 1).card : ℝ) := by
  rw [onesSum,h _ (by simp),← sum_filter,sum_const]
  simp

lemma cap (h : Represents A k) {m : ℤ} (hm : 0 ≤ m) (hc : overSum A m = 0)
    (i : Fin n) : |vec k i| ≤ (m:ℝ) := by
  rw [overSum,h _ (by simp [hm])] at hc
  have he := single_le_sum (f := fun j => max 0 (((k j).natAbs:ℤ)-m))
    (fun j _ => le_max_left _ _) (mem_univ i)
  rw [hc] at he
  have hi := sub_nonpos.mp ((le_max_right _ _).trans he)
  simpa [vec] using (show (((k i).natAbs:ℤ):ℝ) ≤ m by exact_mod_cast hi)

lemma charges (h : Represents A k) {m : ℤ} (hm : 0 ≤ m) :
    (chargeSum A m : ℝ) = ∑ i, max 0 (3*|vec k i|-(m:ℝ)) := by
  rw [chargeSum,h _ (by simp [hm])]
  simp [vec]

end Represents
end Halfspace.Two.Test
