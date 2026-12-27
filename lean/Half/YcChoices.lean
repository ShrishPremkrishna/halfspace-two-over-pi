import Half.YcMatrix
import Half.Slices

/-! # From the ternary choices to a lower bound on the balanced-slice mean -/

namespace Halfspace.FlatCert
open Finset Y
noncomputable section

variable {n l k : ℕ} (z : ℕ → ℝ)

def ones (x : Cube l) : ℕ := ∑ i, if x i then 1 else 0

def layer (k : ℕ) (F : Cube l → ℝ) : ℝ :=
  ∑ x, if ones x = k then F x else 0

lemma layer_succ (F : Cube (l+1) → ℝ) :
    layer k F = (if k = 0 then 0 else layer (k-1) (fun x : Cube l => F (Fin.cons true x))) +
      layer k (fun x : Cube l => F (Fin.cons false x)) := by
  unfold layer
  rw [← (Fin.consEquiv fun _ : Fin (l+1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  have ht (x : Cube l) : ones (Fin.cons true x : Cube (l+1)) = ones x + 1 := by
    unfold ones; rw [Fin.sum_univ_succ]; simp [add_comm]
  have hf (x : Cube l) : ones (Fin.cons false x : Cube (l+1)) = ones x := by
    unfold ones; rw [Fin.sum_univ_succ]; simp
  cases k <;> simp [Fin.consEquiv_apply, ht, hf]

lemma layer_slice (F : Cube n → ℝ) : layer (n/2) F = ∑ x : Slice n, F x.val := by
  have h (x : Cube n) : ones x = #{i | x i = true} := by simp [ones, sum_boole]
  simp only [layer, h, ← sum_filter]
  exact sum_subtype _ (fun x => by simp) F

def tailForm (n : ℕ) (z : ℕ → ℝ) (l : ℕ) (s : Row) (x : Cube l) : ℝ :=
  ev n z s + lin (fun i => ev n z (a n (n-l+i))) x

lemma tail_true (hl : l+1 ≤ n) (s : Row) (x : Cube l) :
    tailForm n z (l+1) s (Fin.cons true x) =
    tailForm n z l (fun j => s j + a n (n-(l+1)) j) x := by
  have h (i : Fin l) : n - (l+1) + (i.val+1) = n - l + i.val := by omega
  simp [tailForm, lin_cons, sg, Fin.tail_def, h, ev_add, add_assoc]

lemma tail_false (hl : l+1 ≤ n) (s : Row) (x : Cube l) :
    tailForm n z (l+1) s (Fin.cons false x) =
    tailForm n z l (fun j => s j - a n (n-(l+1)) j) x := by
  have h (i : Fin l) : n - (l+1) + (i.val+1) = n - l + i.val := by omega
  unfold tailForm; rw [ev_sub]
  simp [lin_cons, sg, Fin.tail_def, h, sub_eq_add_neg, add_assoc]

def ceilingTerm (n : ℕ) (z : ℕ → ℝ) (t : ℝ) := max (10000 * |t|) (7071 * n * z n)

lemma choices_le (hl : l ≤ n) (code k m : ℕ) (s : Row) :
    ev n z (fun j => choices n code j l k m (s j)) ≤
    layer k (fun x => ceilingTerm n z (tailForm n z l s x)) := by
  induction l generalizing k m s with
  | zero =>
    by_cases hk : k = 0
    · subst k
      simp only [choices, ite_true, layer, ones, Finset.univ_eq_empty, sum_empty,
        tailForm, lin, add_zero, Fintype.sum_unique, ceilingTerm]
      by_cases hd : code / 3^m % 3 = 0
      · simp only [hd, ite_true, ev_mul, Int.cast_ofNat]
        exact le_max_of_le_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
      by_cases he : code / 3^m % 3 = 1
      · simp only [he, Nat.one_ne_zero, ite_false, ite_true, ev_mul, Int.cast_neg, Int.cast_ofNat]
        rw [neg_mul, ← mul_neg]
        exact le_max_of_le_left (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
      simp only [hd, he, ite_false, ev_mul, ev_unit z (show n < n+2 by omega)]
      push_cast
      exact le_max_right _ _
    · simp [choices, hk, Ne.symm hk, ev, layer, ones]
  | succ l ih =>
    by_cases hk : k > l+1
    · simp only [choices, hk, ite_true, ev, Int.cast_zero, zero_mul, sum_const_zero]
      apply sum_nonneg
      intro x _
      split
      · exact le_max_of_le_left (by positivity)
      exact le_rfl
    have h := ih (by omega) k (2*m) (fun j => s j - a n (n-(l+1)) j)
    rw [layer_succ]
    simp only [choices, hk, ite_false, ev_add, tail_true z hl, tail_false z hl]
    apply add_le_add _ h
    by_cases h0 : k = 0
    · simp [h0, ev]
    simp only [h0, ite_false]
    exact ih (by omega) _ _ _

/-- The form of the last linear constraint used by the certificate. -/
def MeanBound (M : ℕ) (v : Fin n → ℝ) (b r : ℝ) : Prop :=
  (∑ x : Slice n, max |lin v x.val + b| (0.7071*r)) ≤
    (n.choose (n/2) : ℝ) * (M / 100000 : ℝ)

lemma expectation_nonneg {M : ℕ} {v : Fin n → ℝ} {b r : ℝ}
    (ht : z (n+1) = 1) (hb : z (n-1) = b) (hr : z n = r)
    (ha : ∀ i : Fin n, ev n z (a n i) = n * v i)
    (hm : MeanBound M v b r) (code : ℕ) :
    0 ≤ ev n z (row n M (n.choose (n/2)) code) := by
  have h := choices_le z (le_refl n) code (n/2) 0 (fun j => (n : ℤ)*unit (n-1) j)
  rw [layer_slice] at h
  have htail (x : Cube n) : tailForm n z n (fun j => (n : ℤ)*unit (n-1) j) x =
      n * (lin v x + b) := by
    simp only [tailForm, ev_mul, Int.cast_natCast, ev_unit z (show n-1 < n+2 by omega),
      hb, Nat.sub_self, zero_add, ha, lin, mul_assoc, ← mul_sum]
    rw [add_comm, mul_add]
  have hterm (x : Cube n) : ceilingTerm n z (n * (lin v x + b)) =
      (10000 * n) * max |lin v x + b| (0.7071*r) := by
    rw [ceilingTerm, hr, abs_mul, Nat.abs_cast, mul_max_of_nonneg _ _ (by positivity)]
    congr 1 <;> ring
  simp only [htail, hterm, ← mul_sum] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  unfold row
  rw [ev_sub, ev_mul, ev_mul, ev_unit z (by omega), ht]
  push_cast
  linarith only [hh]

end
end Halfspace.FlatCert
