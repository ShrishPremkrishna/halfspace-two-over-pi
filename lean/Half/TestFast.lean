import Half.TestPilot

/-! # Faster grouped sums for the direct test

Count already selected coordinates once per group. In particular, when
a group is exhausted, there is no need to evaluate its marked product.
-/
namespace Halfspace.Two.Test
open Finset
variable {g : Groups} {n : ℕ} {w : Fin n → ℕ}

def reduceSum (r : ℕ → ℕ) (F : ℕ → ℤ) : Groups → ℤ
  | [] => 0
  | (a,m)::g =>
    let c := r a
    let z := reduceSum r F g
    if m == c then z else ((m : ℤ) - c) * F a + z

def used (i a : ℕ) : ℕ := if a == i then 1 else 0

def reduce2 (i j : ℕ) (F : ℕ → ℤ) (g : Groups) :=
  reduceSum (fun a => used i a + used j a) F g

def reduce3 (i j k : ℕ) (F : ℕ → ℤ) (g : Groups) :=
  reduceSum (fun a => used i a + used j a + used k a) F g

private lemma reduce_eq (r : ℕ → ℕ) (F : ℕ → ℤ) (g : Groups) :
    reduceSum r F g = groupSum g F -
      ((g.map Prod.fst).map fun a => (r a : ℤ) * F a).sum := by
  induction g with
  | nil => simp [reduceSum, groupSum]
  | cons p g ih =>
    obtain ⟨a,m⟩ := p
    simp only [reduceSum, ih, groupSum, List.map_cons, List.sum_cons, nsmul_eq_mul,
      beq_iff_eq]
    split
    · subst m; ring
    · ring

private lemma used_eq (hd : (g.map Prod.fst).Nodup) {i : ℕ} (hi : i ∈ types g)
    {F : ℕ → ℤ} (h0 : F 0 = 0) :
    ((g.map Prod.fst).map fun a => (used i a : ℤ) * F a).sum = F i := by
  let s := g.map Prod.fst
  have he : (s.map fun a => (used i a : ℤ) * F a).sum =
      ∑ a ∈ s.toFinset, if a = i then F a else 0 := by
    simp only [used, beq_iff_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum, List.toFinset_val, hd.dedup]
    rfl
  rw [he, sum_ite_eq']
  split
  · rfl
  · rename_i hn
    have hi' : i = 0 := (List.mem_cons.mp hi).resolve_right (by simpa [s] using hn)
    rw [hi', h0]

lemma reduce2_eq (hd : (g.map Prod.fst).Nodup) {i j : ℕ}
    (hi : i ∈ types g) (hj : j ∈ types g) {F : ℕ → ℤ} (h0 : F 0 = 0) :
    reduce2 i j F g = rest g [i,j] F := by
  simp only [reduce2, reduce_eq, Nat.cast_add, add_mul, List.sum_map_add,
    used_eq hd hi h0, used_eq hd hj h0, rest, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

lemma reduce3_eq (hd : (g.map Prod.fst).Nodup) {i j k : ℕ}
    (hi : i ∈ types g) (hj : j ∈ types g) (hk : k ∈ types g)
    {F : ℕ → ℤ} (h0 : F 0 = 0) :
    reduce3 i j k F g = rest g [i,j,k] F := by
  simp only [reduce3, reduce_eq, Nat.cast_add, add_mul, List.sum_map_add, used_eq hd hi h0,
    used_eq hd hj h0, used_eq hd hk h0, rest, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, add_assoc]

def others (i j : Fin n) := ({i,j} : Finset (Fin n))ᶜ

lemma rest2 (hw : Matches w g) {i j : Fin n} (h : i ≠ j)
    {F : ℕ → ℤ} (h0 : F 0 = 0) :
    rest g [w i,w j] F = ∑ k ∈ others i j, F (w k) := by
  rw [rest, ← hw.sum_all _ h0, ← sum_add_sum_compl ({i,j} : Finset (Fin n))]
  simp [h, others]

lemma rest3 (hw : Matches w g) {i j k : Fin n} (h : i ≠ j) (hk : k ∈ others i j)
    {F : ℕ → ℤ} (h0 : F 0 = 0) :
    rest g [w i,w j,w k] F = ∑ l ∈ (others i j).erase k, F (w l) := by
  have he := rest2 hw h h0
  rw [← add_sum_erase _ _ hk] at he
  simp [rest] at he ⊢
  linarith

end Halfspace.Two.Test
