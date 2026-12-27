import Half.YaPerm
import Half.YbSame

/-! # Compare the two pair events by swapping a distinguished bit

On the unequal event swap the second bit with any other bit equal to
the first. Each string on the equal event has exactly n/2 preimages
counting the marked swap. Averaging before taking absolute values gives
a linear form on the unequal event. This uses the same balanced slice
of size n-2 as the same-sign projection.
-/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {i j : Fin n} {u : Fin n → ℝ}

def matchBit (i l : Fin n) (x : Slice n) : ℝ := if x.val i = x.val l then 1 else 0

lemma sum_match (he : Even n) (i : Fin n) (x : Slice n) : ∑ l, matchBit i l x = (n:ℝ)/2 := by
  have h (l : Fin n) : matchBit i l x = 1/2 + sg (x.val i)/2 * sg (x.val l) := by
    unfold matchBit; cases x.val i <;> cases x.val l <;> norm_num [sg]
  simp only [h, sum_add_distrib, ← mul_sum, slice_sum he x, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_zero, add_zero]; ring

lemma sum_mismatch (he : Even n) (i : Fin n) (x : Slice n) :
    ∑ l ∈ univ.erase i, mismatch i l x = (n:ℝ)/2 := by
  have h (l : Fin n) : mismatch i l x = 1 - matchBit i l x := by
    unfold matchBit mismatch; split_ifs <;> grind
  have hh := add_sum_erase univ (fun l => mismatch i l x) (mem_univ i)
  rw [show mismatch i i x = 0 by simp [mismatch], zero_add] at hh
  rw [hh, sum_congr rfl fun l _ => h l, sum_sub_distrib, sum_match he, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

lemma match_swap (hij : i ≠ j) (l : Fin n) (hli : l ≠ i) (x : Slice n) :
    mismatch i j (permSlice (Equiv.swap j l) x) * matchBit i l (permSlice (Equiv.swap j l) x) =
      matchBit i j x * mismatch i l x := by
  simp only [mismatch, matchBit, permSlice_apply, Equiv.swap_apply_of_ne_of_ne hij hli.symm,
    Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

def marked (i j l : Fin n) (f : TestFn n q) (x : Slice n) (y : Cube q) : ℝ :=
  mismatch i j x * matchBit i l x * f (permSlice (Equiv.swap j l) x) y

lemma marked_mean (he : Even n) (hij : i ≠ j) (f : TestFn n q) :
    E (fun x y => ∑ l ∈ univ.erase i, |marked i j l f x y|) =
      (n:ℝ)/2 * E (fun x y => |f x y| * matchBit i j x) := by
  have h (l : Fin n) (hl : l ∈ univ.erase i) :
      E (fun x y => |marked i j l f x y|) =
        E (fun x y => mismatch i l x * (|f x y| * matchBit i j x)) := by
    rw [← E_equiv (permSlice (Equiv.swap j l))]
    refine E_congr fun x y => ?_
    have hx : permSlice (Equiv.swap j l) (permSlice (Equiv.swap j l) x) = x := by
      apply Subtype.ext; funext u; simp
    rw [marked, match_swap hij l (ne_of_mem_erase hl), hx, abs_mul, abs_of_nonneg (by
      unfold matchBit mismatch; split_ifs <;> norm_num : 0 ≤ matchBit i j x * mismatch i l x)]
    ring
  rw [E_sum, sum_congr rfl h, ← E_sum, ← E_mul_left]
  exact E_congr fun x y => by rw [← sum_mul, sum_mismatch he]

lemma swap_point (he : Even n) (hu : ∑ l, u l = 0) (hr : u i = u j)
    (v : Fin q → ℝ) (x : Slice n) (y : Cube q) (hx : x.val i ≠ x.val j) :
    ∑ l ∈ univ.erase i, matchBit i l x * form u v (permSlice (Equiv.swap j l) x) y =
      ((n:ℝ)/2-2) * lin u x.val + n*u i*sg (x.val i) + (n/2-1)*lin v y := by
  have hsg : sg (x.val j) = -sg (x.val i) := by
    cases hi : x.val i <;> cases hj : x.val j <;> simp [sg] <;> grind
  have h (l : Fin n) : matchBit i l x * form u v (permSlice (Equiv.swap j l) x) y =
      matchBit i l x * (form u v x y + 2*u i*sg (x.val i)) -
      (sg (x.val i)*u l + u l*sg (x.val l)) := by
    have hd : form u v x y - form u v (permSlice (Equiv.swap j l) x) y =
        (u j-u l)*(sg (x.val j)-sg (x.val l)) := by
      rw [form, form, add_sub_add_right_eq_sub]; exact swap_diff _ _ _ _
    unfold matchBit; split_ifs with h'
    · rw [hsg, ← h', ← hr] at hd; rw [← h']; linarith
    · have hl : sg (x.val l) = -sg (x.val i) := by
        cases hi : x.val i <;> cases hj : x.val l <;> simp [sg] <;> grind
      rw [hl]; ring
  let f := fun l => matchBit i l x * form u v (permSlice (Equiv.swap j l) x) y
  have h₁ : ∑ l, f l = n/2 * (form u v x y + 2*u i*sg (x.val i)) - lin u x.val := by
    unfold f
    rw [sum_congr rfl fun l _ => h l, sum_sub_distrib, ← sum_mul, sum_match he, sum_add_distrib,
      ← mul_sum, hu, mul_zero, zero_add]; rfl
  have h₂ : f i = form u v x y := by
    unfold f; rw [h, show matchBit i i x = 1 by simp [matchBit]]; ring
  rw [← add_sum_erase univ f (mem_univ i), h₂] at h₁
  change ∑ l ∈ univ.erase i, f l = _
  unfold form at h₁; linarith

end
end Halfspace.Y
