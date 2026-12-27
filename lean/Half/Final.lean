import Half.Join
import Half.SelA
import Half.SelGridJoin
import Half.TreeEnd
import Half.FullBlocks
import Half.SelGridReplay

/-! # The affine halfspace inequality

The imported proofs cover the 176 potential boxes, both trees and all blocks.
Rationality of the Fourier coefficients and irrationality of π give strictness. -/

namespace Halfspace
open Real Two Two.Sel.Middle

private theorem strict_of_boolean {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hw : 2 / π ≤ (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2) :
    2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := by
  let g : Cube n → ℚ := fun x => if f x = 1 then 1 else -1
  let y : Bool → ℚ := fun b => if b then 1 else -1
  have hg (x) : (g x : ℝ) = f x := by
    rcases hf x with h | h <;> norm_num [g,h]
  have hy (b) : (y b : ℝ) = sg b := by cases b <;> norm_num [y,sg]
  let q : ℚ := ((∑ x, g x) / 2^n)^2 + ∑ i : Fin n, ((∑ x, g x * y (x i)) / 2^n)^2
  have hq : (q : ℝ) = (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := by
    simp [q, Ex, hg, hy]
  refine lt_of_le_of_ne hw ?_
  rw [← hq]
  intro he
  have hp : 0 < (q : ℝ) := he ▸ (by positivity : (0 : ℝ) < 2 / π)
  apply irrational_pi.ne_rat (2 / q)
  push_cast
  exact (eq_div_iff hp.ne').mpr (by rw [mul_comm, ← he, div_mul_cancel₀ _ pi_pos.ne'])

theorem weight_ge_two_div_pi
    (n : ℕ) (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 :=
  Two.affine 0.20 0.80 blocks_upperContacts small_upperContacts
    (Large.raise selection_eight_tenths (by norm_num))
    (Grid.middle grid_checked high_upperContacts concentrated_upperContacts) n a s b hb

theorem weight_gt_two_div_pi
    (n : ℕ) (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := by
  intro f
  refine strict_of_boolean f ?_ (weight_ge_two_div_pi n a s b hb)
  intro x
  dsimp [f]
  split
  · exact hb
  · rename_i h
    exact (sign_apply_eq_of_ne_zero _ (sub_ne_zero.mpr h)).symm

theorem odonnell
    {n : ℕ} (_hn : 1 ≤ n) (f : Cube n → ℝ)
    (hf : ∃ (a : Fin n → ℝ) (s : ℝ), ∀ x, f x = if s ≤ lin a x then 1 else -1) :
    2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := by
  obtain ⟨a,s,h⟩ := hf
  have he : f = fun x => if lin a x = s then 1 else Real.sign (lin a x - s) := by
    funext x
    rw [h]
    rcases lt_trichotomy (lin a x) s with l | e | g
    · rw [ite_eq_right l.not_ge, ite_eq_right l.ne, sign_of_neg (sub_neg.mpr l)]
    · rw [ite_eq_left e.ge, ite_eq_left e]
    · rw [ite_eq_left g.le, ite_eq_right g.ne', sign_of_pos (sub_pos.mpr g)]
  rw [he]
  exact weight_gt_two_div_pi n a s 1 (Or.inl rfl)

end Halfspace
