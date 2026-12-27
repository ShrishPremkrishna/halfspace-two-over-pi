import Half.SelNear

/-! # Region A, analytic constants -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Finset
noncomputable section

lemma exp_certificate {x y t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hx : x ≤ -(n+t))
    (hy : 0 ≤ y) (h : 1 ≤ y*(2.718^n*(1+t+t^2/2))) : exp x ≤ y := by
  refine (exp_le_exp.mpr hx).trans ?_
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _), exp_add,
    show exp (n:ℝ) = exp 1 ^ n by simp]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) n)
      (quadratic_le_exp_of_nonneg ht) (by positivity) (by positivity)) hy)

lemma kappa_lower : 0.797 ≤ kappa := by
  unfold kappa
  rw [le_sqrt (by norm_num) (by positivity), le_div_iff₀ pi_pos]
  linarith [pi_lt_d4]

lemma small_weak : weakCost (1/4) 0.20 0.20 0.7 1.245 ≤ 0.00169 := by
  have hf : exp (-(π^2/2-0.7)*1.245^2) ≤ 0.0015 := by
    apply exp_certificate 6 (t := 0.55) <;> norm_num
    nlinarith [pi_gt_d4]
  have ho : exp (-0.7/(4*0.20^2)) ≤ 0.014 := by
    apply exp_certificate 4 (t := 0.375) <;> norm_num
  have hz : zeroCost 0.7 0.20 ≤ 0.4 := by
    unfold zeroCost
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hr : √(π/0.7) ≤ 2.12 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, (div_le_iff₀ (by norm_num)).mpr (by linarith [pi_lt_d4])⟩
  have hc : cellCost 0.7 0.20 ≤ 4.1 := by
    unfold cellCost
    calc
      _ ≤ (2.12:ℝ)* (3.1416^2/6) + (4*2.12/0.7)*0.20^2*(3.1416^4/90) := by
        gcongr <;> exact pi_lt_d4.le
      _ ≤ _ := by norm_num
  unfold weakCost
  calc
    _ ≤ (1:ℝ)/4*0.0015*(4.1+0.4) := by
      have hc₀ : 0 ≤ cellCost 0.7 0.20 := by unfold cellCost; positivity
      have hz₀ : 0 ≤ zeroCost 0.7 0.20 := by unfold zeroCost; positivity
      gcongr
    _ ≤ _ := by norm_num

lemma small_truncation : truncation 0.04 2.5 ≤ 0.000001 := by
  have hn : normal 2.5 ≤ 1/10^10 := by
    unfold normal
    apply exp_certificate 25 (t := 0) <;> norm_num
    nlinarith [pi_gt_d2]
  have hp : 3 ≤ π := by linarith [pi_gt_d2]
  have hu : π ≤ 4 := by linarith [pi_lt_d2]
  have h₀ : 0 ≤ normal 2.5 := (exp_pos _).le
  have h₂ : tailSecond 2.5 ≤ 0.00000001 := by
    unfold tailSecond bell
    calc
      _ ≤ ((1:ℝ)/10^10)/(3^2*2.5) + (4*2.5)^1*(1/10^10)/3 := by gcongr
      _ ≤ _ := by norm_num
  have h₄ : tailFourth 2.5 ≤ 0.0000001 := by
    unfold tailFourth bell
    calc
      _ ≤ (3:ℝ)*0.00000001 + (4*2.5)^3*(1/10^10)/3 := by gcongr
      _ ≤ _ := by norm_num
  unfold truncation
  linarith

theorem small_cost {b : ℝ} (hb : b^2 ≤ 0.04) :
    kappa*0.037 + weakCost (1/4) 0.20 0.20 0.7 1.245 + truncation 0.04 2.5 +
      kappa/(3*2.75^2) ≤ kappa*fullGain (b^2) := by
  have h := mul_le_mul_of_nonneg_left (fullGain_lower (sq_nonneg b) (by linarith)) kappa_pos.le
  rw [show kappa/(3*2.75^2) = kappa*(16/363) by ring]
  linarith only [h, kappa_lower, small_weak, small_truncation]

end
end Halfspace.Two.Sel
