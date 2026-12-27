import Half.YbFourth
import Half.YbCut

/-! # The conditional first moment when two distinguished bits disagree -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {i j : Fin n}

def mismatch (i j : Fin n) (x : Slice n) : ℝ := if x.val i ≠ x.val j then 1 else 0

lemma mismatch_prob (hij : i ≠ j) (he : Even n) :
    sm (mismatch i j) = n/(2*(n-1) : ℝ) := by
  have h (x : Slice n) : mismatch i j x = 1/2 - 1/2*(sg (x.val i)*sg (x.val j)) := by
    unfold mismatch; cases x.val i <;> cases x.val j <;> norm_num [sg]
  rw [funext h, sm_sub, sm_mul, sm_const, slice_cov he i j hij]
  have hh : (n:ℝ) ≠ 1 := by
    have h : 2 ≤ n := by have := i.isLt; have := j.isLt; omega
    have : (2:ℝ) ≤ n := by exact_mod_cast h
    linarith
  field_simp; ring

lemma sm_raw (f : Slice n → ℝ) : sm f = (∑ x, f x) / Fintype.card (Slice n) := by simp [sm, E]

lemma restricted_mean (hij : i ≠ j) (he : Even n) (e : Rest i j) (f : Slice n → ℝ) :
    sm (fun x => f x * mismatch i j x) =
      (n:ℝ)/(2*(n-1))*sm (fun z => (f (extendSlice hij he e z true) + f (extendSlice hij he e z false))/2) := by
  have ht := extend_sum hij he e (fun _ => 1)
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, one_mul, mul_one] at ht
  rw [← mismatch_prob hij he, sm_raw, sm_raw, sm_raw]
  unfold mismatch
  rw [← extend_sum hij he e f, ← ht]
  simp only [Fintype.sum_bool, ← sum_div]
  have h := slice_pos (n-2)
  have h' := slice_pos n
  push_cast
  field_simp

lemma restricted_form (hij : i ≠ j) (he : Even n) (e : Rest i j) (u : Fin n → ℝ) (v : Fin q → ℝ) :
    E (fun x y => |form u v x y| * mismatch i j x) =
      (n:ℝ)/(2*(n-1))*E (fun x y => |form (subVec e u) (Fin.cons (u i-u j) v) x y|) := by
  rw [E_sm, E_sm]
  simp only [Ex_mul_right]
  rw [restricted_mean hij he e]
  congr 1; apply congrArg sm; funext x
  rw [Ex_succ, Ex_div, Ex_add]
  simp only [form, lin_extend, lin_cons, Fin.cons_zero, Fin.tail_cons, sg]
  congr 2 <;> apply Ex_congr <;> intro y <;> congr 1 <;> ring

lemma center_rest (hn : 6 ≤ n) (hij : i ≠ j) (e : Rest i j) (u : Fin n → ℝ)
    (hu : ∑ l, u l = 0) :
    let w := fun l => subVec e u l - (-(u i+u j)/(n-2 : ℝ))
    (∑ l, w l) = 0 ∧ dot w w = dot u u - u i^2 - u j^2 - (u i+u j)^2/(n-2) := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < (n:ℝ)-2 := by linarith
  have hc : ((n-2:ℕ) : ℝ) = (n:ℝ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [split_rest hij e] at hu
  have hs : ∑ l, subVec e u l = -(u i+u j) := by unfold subVec; linarith
  have hs' : ∑ l, subVec e u l ^ 2 = dot u u - u i^2 - u j^2 := by
    rw [dot_self_eq,split_rest hij e]; unfold subVec; ring
  dsimp only
  constructor
  · rw [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc, mul_div_cancel₀ _ hm.ne', sub_self]
  · rw [dot_self_eq]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hs, hs', sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
    field_simp; ring

lemma mismatch_lower (hn : 6 ≤ n) (he : Even n) (hij : i ≠ j) (u : Fin n → ℝ) (v : Fin q → ℝ)
    (hu : ∑ l, u l = 0) {D : ℝ}
    (hd : D^2 ≤ dot u u + dot v v - 2*u i*u j - (u i+u j)^2/(n-2)) :
    (n:ℝ)/(2*(n-1))*(m0 (n-2)*D) ≤ E (fun x y => |form u v x y| * mismatch i j x) := by
  let e := restIndex hij
  let w := fun l => subVec e u l - (-(u i+u j)/(n-2 : ℝ))
  let z : Fin (q+1) → ℝ := Fin.cons (u i-u j) v
  obtain ⟨hw,hw'⟩ := center_rest hn hij e u hu
  have hz : dot z z = (u i-u j)^2 + dot v v := by
    rw [dot_succ]; simp [z, sq]
  have hd' : D ≤ √(dot w w + dot z z) := by
    apply le_sqrt_of_sq_le; unfold w; rw [hw',hz]; linarith
  have h := form_lower (by omega : 4 ≤ n-2) (even_rest he) hw z
  simp only [centered_form (even_rest he)] at h
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  rw [restricted_form hij he e]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hd' (sqrt_nonneg _)).trans h)
    (div_nonneg (by positivity) (by linarith))

end
end Halfspace.Y
