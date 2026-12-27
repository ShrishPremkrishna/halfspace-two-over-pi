import Half.YdCosine

/-! # The mean matching cost is below one -/

namespace Halfspace.Y.Matching
open Real Finset

variable {n q : ℕ}

private lemma polynomial {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2/25-t/40-t^2/600+13*t^3/9600+t^4/6400+t^5/6400 := by
  rcases le_or_gt t 2 with h|h
  · have h₁ : 0 ≤ 2/25-t/40-t^2/600 := by nlinarith
    exact add_nonneg (add_nonneg (add_nonneg h₁ (by positivity)) (by positivity)) (by positivity)
  have hh : 0 ≤ t-2 := by linarith
  calc
    0 ≤ 1/24 + (t-2)/480 + 109*(t-2)^2/4800 + 17*(t-2)^3/1920 +
        11*(t-2)^4/6400 + (t-2)^5/6400 := by positivity
    _ = _ := by ring

lemma exp_minorant {t : ℝ} (ht : 0 ≤ t) : 0.42*t - 0.06*t^2 ≤ 1-exp (-t/2) := by
  have h₀ : 0 ≤ 1-0.42*t+0.06*t^2 := by nlinarith [sq_nonneg (t-3.5)]
  have h := mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg
    (show 0 ≤ t/2 by positivity) 5) h₀
  have h' : 1 ≤ (1-0.42*t+0.06*t^2)*exp (t/2) := by
    apply le_trans _ h
    norm_num [sum_range_succ, Nat.factorial]
    linarith only [mul_nonneg ht (polynomial ht)]
  rw [neg_div, exp_neg, ← one_div]
  have := (div_le_iff₀ (exp_pos _)).mpr h'
  linarith

lemma avg_lt_one {Z : Perm n → ℝ} (hz : ∀ σ, 0 ≤ Z σ)
    (hm : avg (fun σ => Z σ ^ 2) ≤ avg Z + 11/9 * avg Z ^ 2)
    (hp : 1-0.2834 ≤ avg (fun σ => exp (-(Z σ)/2))) : avg Z < 1 := by
  by_contra! h
  let μ := avg Z
  have hμ : 0 < μ := lt_of_lt_of_le zero_lt_one h
  have h₁ : avg (fun σ => Z σ/μ) = 1 := by rw [avg_div]; exact div_self hμ.ne'
  have h₂ : avg (fun σ => (Z σ/μ)^2) ≤ 20/9 := by
    simp only [div_pow, avg_div]
    rw [div_le_iff₀ (by positivity)]
    apply hm.trans
    change μ + 11/9 * μ^2 ≤ _
    nlinarith [show 1 ≤ μ from h]
  have h₃ (σ : Perm n) : 0.42*(Z σ/μ)-0.06*(Z σ/μ)^2 ≤ 1-exp (-(Z σ)/2) := by
    apply (exp_minorant (div_nonneg (hz σ) hμ.le)).trans
    have h' : Z σ/μ ≤ Z σ := div_le_self (hz σ) h
    exact sub_le_sub le_rfl (exp_le_exp.mpr (by linarith))
  have h₄ := avg_mono h₃
  rw [avg_sub, avg_mul, avg_mul, h₁, avg_sub, avg_const] at h₄
  linarith

lemma loss_nn (θ : Fin n → ℝ) (i j : Fin n) : 0 ≤ loss θ i j := sq_nonneg _
lemma loss_le (θ : Fin n → ℝ) (i j : Fin n) : loss θ i j ≤ 1 := by
  unfold loss; linarith [sin_sq_add_cos_sq (θ i-θ j), sq_nonneg (cos (θ i-θ j))]
lemma loss_diag (θ : Fin n → ℝ) (i : Fin n) : loss θ i i = 0 := by simp [loss]
lemma energy_nn (θ : Fin n → ℝ) : 0 ≤ energy θ := sum_nonneg fun _ _ => sq_nonneg _

lemma mean_lt (hn : 12 ≤ n) (he : Even n) (θ : Fin n → ℝ) (φ : Fin q → ℝ)
    (hp : 1-0.2834 ≤ E (fun x y => cos (form θ φ x y))) :
    energy φ + avg (cost (loss θ)) < 1 := by
  have h := avg_lt_one (Z := fun σ => energy φ + cost (loss θ) σ)
    (fun σ => add_nonneg (energy_nn _) (cost_nn _ (loss_nn _) σ))
    (second_shift _ hn he (loss_diag _) (loss_nn _) (loss_le _) (energy_nn φ))
    (hp.trans (cos_bound he θ φ))
  rwa [avg_add, avg_const] at h

end Halfspace.Y.Matching
