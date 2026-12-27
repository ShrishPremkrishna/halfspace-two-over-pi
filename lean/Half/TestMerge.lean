import Half.TestFrequency

/-! # Cancellation of a signed pair

Remove the second coordinate from both forms by subtracting a multiple
of the pair. Its sign is now free. Flipping this sign gives exactly one
cancelling assignment, even when a selected block weight was zero.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b u : Fin n → ℝ}

structure PairData (b : Fin n → ℝ) where
  i : Fin n
  j : Fin n
  s : ℤ
  t : ℤ
  ne : i ≠ j
  left : s = 1 ∨ s = -1
  right : t = 1 ∨ t = -1
  eq : b = fun l => (if l = i then (s : ℝ) else 0) + (if l = j then (t : ℝ) else 0)

lemma pair_data (h : IsPair b) : Nonempty (PairData b) := by
  obtain ⟨i,j,s,t,hij,hs,ht,hb⟩ := h
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · exact ⟨⟨i,j,1,1,hij,.inl rfl,.inl rfl,by simpa using hb⟩⟩
  · exact ⟨⟨i,j,1,-1,hij,.inl rfl,.inr rfl,by simpa using hb⟩⟩
  · exact ⟨⟨i,j,-1,1,hij,.inr rfl,.inl rfl,by simpa using hb⟩⟩
  · exact ⟨⟨i,j,-1,-1,hij,.inr rfl,.inr rfl,by simpa using hb⟩⟩

namespace PairData
variable (a : PairData b)

def merge (k : Fin n → ℤ) (l : Fin n) : ℤ :=
  k l - k a.j * a.t * ((if l = a.i then a.s else 0) + (if l = a.j then a.t else 0))

def drop (u : Fin n → ℝ) := u - (u a.j * (a.t:ℝ)) • b

lemma vec_merge (k : Fin n → ℤ) : vec (a.merge k) = a.drop (vec k) := by
  funext l
  simp only [vec, merge, drop, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [congrFun a.eq l]

lemma at_j (u : Fin n → ℝ) : a.drop u a.j = 0 := by
  simp only [drop, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, congrFun a.eq a.j]
  rcases a.right with h|h <;> simp [h,a.ne.symm]

lemma on_zero {x : Cube n} (hx : lin b x = 0) (u : Fin n → ℝ) :
    lin (a.drop u) x = lin u x := by rw [drop,lin_sub,lin_smul,hx,mul_zero,sub_zero]

lemma on_flip (x : Cube n) (u : Fin n → ℝ) :
    lin (a.drop u) (fl a.j x) = lin (a.drop u) x := by
  rw [lin_fl, a.at_j, zero_mul, mul_zero, sub_zero]

lemma flip_zero (x : Cube n) : lin b (fl a.j x) = 0 ↔ lin b x ≠ 0 := by
  have he (y : Cube n) : lin b y = a.s * sg (y a.i) + a.t * sg (y a.j) := by
    conv_lhs => rw [a.eq]
    simp [lin,add_mul,sum_add_distrib]
  rw [he,he,sg_fl,sg_fl,ite_eq_right a.ne,ite_eq_left rfl]
  rcases a.left with hs|hs <;> rcases a.right with ht|ht <;>
    cases x a.i <;> cases x a.j <;> norm_num [sg,hs,ht]

lemma even (hk : EvenForm k) : EvenForm (a.merge k) := by
  intro x
  rw [a.vec_merge]
  by_cases hx : lin b x = 0
  · rw [a.on_zero hx]; exact hk x
  rw [← a.on_flip x, a.on_zero ((a.flip_zero x).mpr hx)]
  exact hk _

lemma expectation (k : Fin n → ℤ) (u : Fin n → ℝ) (f : ℝ → ℝ) :
    2 * ties k (fun x => f (lin u x) * (if lin b x = 0 then 1 else 0)) =
      ties (a.merge k) (fun x => f (lin (a.drop u) x)) := by
  let F := fun x => if lin (vec k) x = 0 then f (lin u x) *
      (if lin b x = 0 then 1 else 0) else 0
  let G := fun x => if lin (vec (a.merge k)) x = 0 then f (lin (a.drop u) x) else 0
  have ho (x : Cube n) (hx : lin b x = 0) : F x = G x := by
    simp [F,G,a.vec_merge,a.on_zero hx,hx]
  have hn (x : Cube n) (hx : lin b x ≠ 0) : F x = 0 := by simp [F,hx]
  have hg (x : Cube n) : G (fl a.j x) = G x := by simp only [G,a.vec_merge,a.on_flip]
  change 2 * Ex F = Ex G
  rw [two_mul]
  nth_rw 2 [← Ex_equiv (fl a.j) F]
  rw [← Ex_add]
  apply Ex_congr
  intro x
  by_cases hx : lin b x = 0
  · rw [ho x hx, hn _ (by simpa [a.flip_zero] using hx), add_zero]
  rw [hn x hx, ho _ ((a.flip_zero x).mpr hx), hg x, zero_add]

lemma joint (h : 0 < prob (a.merge k)) : ∃ x, lin (vec k) x = 0 ∧ lin b x = 0 := by
  by_contra! hn
  apply h.ne'
  have he := a.expectation k 0 (fun _ => 1)
  rw [prob, ← he, ties]
  have hz (x : Cube n) : (if lin (vec k) x = 0 then
      (1:ℝ) * (if lin b x = 0 then 1 else 0) else 0) = 0 := by
    split
    · simp [hn x ‹_›]
    · rfl
  simp only [hz,Ex_const,mul_zero]

end PairData
end
end Halfspace.Two.Test
