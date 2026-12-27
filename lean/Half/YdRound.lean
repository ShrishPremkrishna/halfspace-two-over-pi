import Half.YdShift
import Half.SliceMoment

/-! # Rounding the free angles and the slice angles up to a common shift -/

namespace Halfspace.Y
open Real Finset

namespace Matching

variable {n : ℕ}

lemma round_energy (a : Fin n → ℝ) (d t : ℝ) :
    ∃ l : Fin n → ℤ, 16 * (∑ i, (a i/d - (l i:ℝ)/2 - t/(2*π))^2) ≤
      energy (fun i => 2*π/d*a i - t) := by
  let l (i : Fin n) := round ((2*π/d*a i-t)/π)
  refine ⟨l, ?_⟩
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  refine le_trans (le_of_eq ?_) (sin_sq_ge _)
  have h : 2*π/d*a i-t - π*l i = 2*π*(a i/d - (l i:ℝ)/2 - t/(2*π)) := by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
    ring
  rw [dpi, sq_abs, h, mul_pow, mul_pow]
  field_simp
  ring

lemma center_contract (u : Fin n → ℝ) (c : ℝ) (hu : ∑ i, u i = 0) :
    dot u u ≤ ∑ i, (u i + c)^2 := by
  simp only [dot_self_eq, add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, hu, mul_zero, zero_mul, add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

lemma round_shift (a : Fin n → ℝ) (d t : ℝ) (ha : ∑ i, a i = 0) (hn : 12 ≤ n) :
    ∃ l : Fin n → ℤ,
      let u := fun i => a i/d - ((l i:ℝ) - (∑ j, (l j:ℝ))/n)/2
      16 * dot u u ≤ energy (fun i => 2*π/d*a i - t) := by
  obtain ⟨l,hl⟩ := round_energy a d t
  refine ⟨l, ?_⟩
  intro u
  let m := (∑ j, (l j:ℝ))/n
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hu : ∑ i, u i = 0 := by
    simp only [u, sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hn', ha, zero_div, sub_self]
  have hh := center_contract u (-m/2-t/(2*π)) hu
  have h (i : Fin n) : u i + (-m/2-t/(2*π)) = a i/d-(l i:ℝ)/2-t/(2*π) := by
    unfold u m; ring
  simp only [h] at hh
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 16)).trans hl

end Matching

open Matching

end Halfspace.Y
