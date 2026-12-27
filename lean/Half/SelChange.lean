import Half.SelJensen
import Half.SelGreedy

/-! # Algebra of a change of cell from a minimum-radius representative -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k w : Fin n → ℤ} {z : ℝ}

def direction (a : Fin n → ℝ) (k w : Fin n → ℤ) :=
  dot (residual a k) (vec w) / mass w

def component (a : Fin n → ℝ) (k w : Fin n → ℤ) (x : ℝ) :=
  direction a k w + x * score a w / mass w

lemma vec_add (k w : Fin n → ℤ) : vec (k+w) = vec k + vec w := by
  ext i
  simp [vec]

lemma score_add (a : Fin n → ℝ) (k w : Fin n → ℤ) :
    score a (k+w) = score a k + score a w := by rw [score, vec_add, dot_add_right]; rfl

lemma radius_change (ha : dot a a = 1) (k w : Fin n → ℤ) :
    radius a (k+w)^2 = radius a k^2 + mass w - score a w^2 -
      2*dot (residual a k) (vec w) := by
  rw [radius_sq ha, radius_sq ha, mass, vec_add, dot_add_self, score_add, residual,
    dot_sub_left, dot_smul_left, mass, mass, show dot a (vec w) = score a w from rfl]
  ring

lemma direction_upper (ha : dot a a = 1) (hm : 0 < mass w)
    (hr : radius a k ≤ radius a (k+w)) :
    direction a k w ≤ 1/2 - score a w^2/(2*mass w) := by
  have h := pow_le_pow_left₀ (radius_nonneg _ _) hr 2
  rw [radius_change ha] at h
  unfold direction
  field_simp
  linarith

lemma direction_cs (ha : dot a a = 1) (hm : 0 < mass w) (k : Fin n → ℤ) :
    |direction a k w| ≤ radius a k / √(mass w) := by
  have h := abs_dot_le (residual a k) (vec w)
  rw [residual_sq ha, sqrt_sq (radius_nonneg _ _), ← mass] at h
  rw [direction, abs_div, abs_of_pos hm]
  refine (div_le_div_of_nonneg_right h hm.le).trans_eq ?_
  rw [div_eq_div_iff hm.ne' (sqrt_pos.mpr hm).ne', mul_assoc, mul_self_sqrt hm.le]

lemma miss_change (h : nearest a z = k+w) :
    miss a z = residual a k + (z-score a k) • a - vec w := by
  rw [miss, h, vec_add, residual, sub_smul]
  abel

lemma miss_component (h : nearest a z = k+w) (hm : 0 < mass w) :
    dot (miss a z) (vec w) / mass w = component a k w (z-score a k) - 1 := by
  rw [miss_change h, dot_sub_left, dot_add_left, dot_smul_left, ← mass, sub_div, div_self hm.ne',
    add_div, component, direction, show dot a (vec w) = score a w from rfl]

lemma dist_change (ha : dot a a = 1) (h : nearest a z = k+w) (hm : 0 < mass w) :
    distSq a z = radius a k^2 + (z-score a k)^2 +
      mass w * (1-2*component a k w (z-score a k)) := by
  rw [distSq_split ha, ← score, ← radius_sq ha, h, score_add, radius_change ha,
    component, direction]
  field_simp
  ring

lemma component_move {A x : ℝ} (hm : 0 < mass w) (ht : |score a w| ≤ A) (k : Fin n → ℤ) :
    |component a k w x - direction a k w| ≤ A * |x| / mass w := by
  rw [component, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hm, mul_comm A]
  gcongr

lemma component_cap {x t : ℝ} (ha : dot a a = 1) (hm : 0 < mass w)
    (hr : radius a k ≤ radius a (k+w)) (ht : |score a w| ≤ t) :
    component a k w x ≤ 1/2 + (2*min t |x| * |x| - (min t |x|)^2)/(2*mass w) := by
  have h := direction_upper ha hm hr
  have hu : 2*x*score a w-score a w^2 ≤ 2*min t |x| * |x| - (min t |x|)^2 := by
    rcases le_total t |x| with hx|hx
    · rw [min_eq_left hx]
      have h₁ := (le_abs_self (x * score a w)).trans_eq (abs_mul _ _)
      nlinarith [sq_abs (score a w), mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx)]
    · rw [min_eq_right hx]
      nlinarith [sq_nonneg (x-score a w), sq_abs x]
  rw [component]
  refine le_trans (add_le_add h le_rfl) ?_
  field_simp
  linarith

lemma change_even {l : Fin n → ℤ} (he : (∑ i, k i) % 2 = 0) (hf : (∑ i, l i) % 2 = 0)
    (hne : l ≠ k) : ∃ m : ℕ, 0 < m ∧ mass (l-k) = 2*m := by
  have h : (∑ i, (l-k) i) % 2 = 0 := by simp only [Pi.sub_apply, sum_sub_distrib]; omega
  obtain ⟨m,hm⟩ := mass_even h
  refine ⟨m, Nat.pos_of_ne_zero ?_, hm⟩
  intro hz
  rw [hz, Nat.cast_zero, mul_zero, mass, dot_self_eq_zero] at hm
  apply hne
  ext i
  have hi := congrFun hm i
  simp only [vec, Pi.sub_apply, Pi.zero_apply, Int.cast_eq_zero, sub_eq_zero] at hi
  exact hi

end
end Halfspace.Two.Sel
