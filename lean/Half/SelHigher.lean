import Half.SelTwelfth

/-! # Lower moments with one exposed coordinate

Use a tangent to x ↦ x^(k+1) under weights aᵢ². Evaluate its remainder
on a largest coordinate only. The slope is chosen using lower bounds
on the largest coordinate and the fourth moment. -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section

lemma power_tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (k : ℕ) :
    (k+1:ℝ)*t^k*x ≤ x^(k+1) + k*t^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    simp only [pow_succ] at ih ⊢
    linarith only [mul_le_mul_of_nonneg_right ih hx,
      mul_nonneg (show 0 ≤ (k+1:ℝ)*t^k by positivity) (sq_nonneg (x-t))]

def remPow (k : ℕ) (t x : ℝ) := x^(k+1) + k*t^(k+1) - (k+1:ℝ)*t^k*x

lemma remPow_mono {x v t : ℝ} (ht : 0 ≤ t) (hv : t ≤ v) (hx : v ≤ x) (k : ℕ) :
    remPow k t v ≤ remPow k t x := by
  have h := power_tangent ((ht.trans hv).trans hx) (ht.trans hv) k
  have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hv k)
    (mul_nonneg (show 0 ≤ (k+1:ℝ) by positivity) (sub_nonneg.mpr hx))
  unfold remPow
  rw [pow_succ v] at h ⊢
  linarith only [h,h']

variable {n : ℕ} {a : Fin n → ℝ}

lemma moment_line (ha : dot a a = 1) {i : Fin n} {v t : ℝ} (ht : 0 ≤ t)
    (hv : t ≤ v) (hi : v ≤ a i ^ 2) (k : ℕ) :
    v*remPow k t v + (k+1:ℝ)*t^k*beta a - k*t^(k+1) ≤ ∑ j, a j^(2*(k+2)) := by
  have h0 (j : Fin n) : 0 ≤ a j^2*remPow k t (a j^2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (power_tangent (sq_nonneg _) ht k))
  have h : v*remPow k t v ≤ ∑ j, a j^2*remPow k t (a j^2) :=
    (mul_le_mul hi (remPow_mono ht hv hi k)
      (sub_nonneg.mpr (power_tangent (ht.trans hv) ht k)) (sq_nonneg _)).trans
      (single_le_sum (fun j _ => h0 j) (mem_univ i))
  have he (x : ℝ) : x^2*remPow k t (x^2) =
      x^(2*(k+2)) + k*t^(k+1)*x^2 - (k+1:ℝ)*t^k*x^4 := by
    rw [pow_mul x 2, pow_succ (x^2) (k+1)]
    unfold remPow
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,← dot_self_eq,ha,mul_one] at h
  unfold beta
  linarith only [h]

/-- A zero residual fourth moment is permitted, even if the bound used for
the fourth moment is below the fourth power of the exposed coordinate. -/
theorem moment_lower (ha : dot a a = 1) {i : Fin n} {v β : ℝ} (hv : 0 ≤ v)
    (hu : v < 1) (hi : v ≤ a i ^ 2) (hb : β ≤ beta a) (hbv : β ≤ v) (k : ℕ) :
    v^(k+2) + (max (β-v^2) 0)^(k+1)/(1-v)^k ≤ ∑ j, a j^(2*(k+2)) := by
  let r := max (β-v^2) 0
  let t := r/(1-v)
  have hd : 0 < 1-v := sub_pos.mpr hu
  have ht : 0 ≤ t := div_nonneg (le_max_right _ _) hd.le
  have ht' : t ≤ v := (div_le_iff₀ hd).mpr (max_le (by linarith)
    (mul_nonneg hv hd.le))
  have hr : (1-v)*t = r := mul_div_cancel₀ r hd.ne'
  have hβ : v^2+r ≤ beta a := by
    unfold r
    rw [add_max]
    apply max_le (by linarith)
    rw [add_zero]
    refine (pow_le_pow_left₀ hv hi 2).trans ?_
    rw [← pow_mul]
    exact single_le_sum (f := fun j => a j^4) (fun j _ => by positivity) (mem_univ i)
  refine le_trans ?_ (moment_line ha ht ht' hi k)
  change v^(k+2) + r^(k+1)/(1-v)^k ≤ _
  rw [pow_succ r, mul_div_right_comm, ← div_pow]
  change v^(k+2) + t^k*r ≤ _
  unfold remPow
  rw [pow_succ v (k+1), pow_succ t]
  linarith only [mul_le_mul_of_nonneg_left hβ
    (show 0 ≤ (k+1:ℝ)*t^k by positivity), congrArg (fun x => (k:ℝ)*t^k*x) hr]

end
end Halfspace.Two.Sel.Middle
