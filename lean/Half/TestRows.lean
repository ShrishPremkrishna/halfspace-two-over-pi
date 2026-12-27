import Half.TestTensor

/-! # Weighted row test for a quartic on products of coordinates

The two possible orders of an identical pair are both exact diagonal
terms. For all other pairs the allocation of the cross term is set by
the positive row weights. -/
namespace Halfspace.Two.Test
open Finset
noncomputable section
variable {n : ℕ} {A : Mat n} {Q : Four n} {v : Fin n → ℝ}

lemma swap_pairs (R : Four n) :
    (∑ i, ∑ j, ∑ l, ∑ s, R i j l s) = ∑ l, ∑ s, ∑ i, ∑ j, R i j l s := by
  calc
    _ = ∑ i, ∑ l, ∑ j, ∑ s, R i j l s := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ l, ∑ i, ∑ j, ∑ s, R i j l s := sum_comm
    _ = ∑ l, ∑ i, ∑ s, ∑ j, R i j l s := sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

private lemma weighted_abs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y q : ℝ) :
    -|q| * b/a*x^2 + -|q| * a/b*y^2 ≤ 2*(q*x*y) := by
  have he : -(|q| * |x| * |y|) ≤ q*x*y := by
    simpa only [abs_mul] using neg_abs_le (q*x*y)
  have h : -|q| * b/a*x^2 + -|q| * a/b*y^2 ≤ 2*(-(|q| * |x| * |y|)) := by
    field_simp
    have hp := mul_nonneg (abs_nonneg q) (sq_nonneg (b*|x|-a*|y|))
    rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at hp
    linarith only [hp]
  exact h.trans (by linarith only [he])

def pay (A : Mat n) (Q : Four n) (i j l s : Fin n) : ℝ :=
  if (i = l ∧ j = s) ∨ (i = s ∧ j = l) then Q i j l s
  else -|Q i j l s| * A l s / A i j

lemma pair_charge (ha : ∀ i j, 0 < A i j) (hs : ∀ i j l s, Q i j l s = Q l s i j)
    (v : Fin n → ℝ) (i j l s : Fin n) :
    pay A Q i j l s * (v i*v j)^2 + pay A Q l s i j * (v l*v s)^2 ≤
      2 * (Q i j l s * (v i*v j) * (v l*v s)) := by
  unfold pay
  rw [← hs i j l s]
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> linarith
  · rename_i h
    rw [ite_eq_right (by grind : ¬ ((l = i ∧ s = j) ∨ (l = j ∧ s = i)))]
    exact weighted_abs (ha i j) (ha l s) _ _ _

/-- Positive weighted row margins imply strict positivity away from zero.
Only the diagonal row margins have to be strict. -/
theorem rows_pos (ha : ∀ i j, 0 < A i j) (hs : ∀ i j l s, Q i j l s = Q l s i j)
    (hr : ∀ i j, 0 ≤ ∑ l, ∑ s, pay A Q i j l s)
    (hd : ∀ i, 0 < ∑ l, ∑ s, pay A Q i i l s) (hv : 0 < dot v v) :
    0 < eval₄ v Q := by
  let R : Four n := fun i j l s => pay A Q i j l s * (v i * v j)^2
  have h₁ : 0 < ∑ i, ∑ j, ∑ l, ∑ s, R i j l s := by
    simp only [R, ← sum_mul]
    have hn (i j : Fin n) := mul_nonneg (hr i j) (sq_nonneg (v i * v j))
    have hnz : v ≠ 0 := fun he => hv.ne' ((dot_self_eq_zero v).mpr he)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hnz
    change v i ≠ 0 at hi
    apply sum_pos' (fun i _ => sum_nonneg fun j _ => hn i j)
    exact ⟨i, mem_univ _, sum_pos' (fun j _ => hn i j)
      ⟨i, mem_univ _, mul_pos (hd i) (sq_pos_of_ne_zero (mul_ne_zero hi hi))⟩⟩
  have h₂ : (∑ i, ∑ j, ∑ l, ∑ s, (R i j l s + R l s i j)) ≤ 2*eval₄ v Q := by
    simp only [eval₄, mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ =>
      sum_le_sum fun s _ => pair_charge ha hs v i j l s
  simp only [sum_add_distrib] at h₂
  rw [← swap_pairs R] at h₂
  linarith only [h₁, h₂]

end
end Halfspace.Two.Test
