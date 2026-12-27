import Half.YdMean

/-! # Choosing one phase shift for all slice angles -/

namespace Halfspace.Y.Matching
open Real Finset

variable {n q : ℕ}

private lemma identity (x y : ℝ) :
    2 * sin (x-y)^2 = 1 - cos (2*x)*cos (2*y) - sin (2*x)*sin (2*y) := by
  have h := cos_two_mul (x-y)
  rw [mul_sub,cos_sub] at h
  linarith [sin_sq_add_cos_sq (x-y)]

lemma double_loss (θ : Fin n → ℝ) :
    2 * (∑ i, ∑ j, loss θ i j) =
      (n:ℝ)^2 - (∑ i, cos (2*θ i))^2 - (∑ i, sin (2*θ i))^2 := by
  simp only [loss, mul_sum, identity, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  simp only [← mul_sum, ← sum_mul]
  ring

lemma shift_loss (θ : Fin n → ℝ) (t : ℝ) :
    2*energy (fun i => θ i - t) =
    n - (∑ i, cos (2*θ i)) * cos (2*t) - (∑ i, sin (2*θ i)) * sin (2*t) := by
  simp only [energy, mul_sum, identity, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← sum_mul]

lemma direction (c s : ℝ) : ∃ t R : ℝ, 0 ≤ R ∧ c^2+s^2 = R^2 ∧
    c*cos (2*t) + s*sin (2*t) = R := by
  let z : ℂ := ⟨c,s⟩
  have hc : ‖z‖ * cos z.arg = c := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * sin z.arg = s := Complex.norm_mul_sin_arg z
  refine ⟨z.arg/2, ‖z‖, norm_nonneg _, ?_, ?_⟩
  · rw [← hc, ← hs, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← hc, ← hs, mul_assoc, mul_assoc,
    ← sq, ← sq, ← mul_add, cos_sq_add_sin_sq, mul_one]

lemma shift_cost (hn : 12 ≤ n) (he : Even n) (θ : Fin n → ℝ)
    (hm : avg (cost (loss θ)) < 1) :
    ∃ t : ℝ, energy (fun i => θ i - t) ≤ avg (cost (loss θ)) := by
  obtain ⟨t, R, hr, hsq, ht⟩ := direction (∑ i, cos (2*θ i)) (∑ i, sin (2*θ i))
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 2*((n:ℝ)-1) := by linarith
  rw [avg_cost _ hn he (loss_diag _), div_lt_iff₀ hp] at hm
  have h₀ := double_loss θ
  have h₁ := shift_loss θ t
  have h₂ : (n:ℝ)-2 < R := by
    by_contra! h
    have h' := pow_le_pow_left₀ hr h 2
    linarith
  have h₃ := energy_nn (fun i => θ i - t)
  refine ⟨t, ?_⟩
  rw [avg_cost _ hn he (loss_diag _), le_div_iff₀ hp]
  have h₄ : 2*energy (fun i => θ i - t) = n-R := by linarith
  have h₅ := mul_le_mul_of_nonneg_left (show 2*((n:ℝ)-1) ≤ n+R by linarith) h₃
  linarith only [h₅, h₀, hsq, congrArg (fun x : ℝ => x*(n+R)) h₄]

lemma shift_energy (hn : 12 ≤ n) (he : Even n) (θ : Fin n → ℝ) (φ : Fin q → ℝ)
    (hp : 1-0.2834 ≤ E (fun x y => cos (form θ φ x y))) :
    ∃ t : ℝ, energy (fun i => θ i - t) + energy φ < 1 := by
  have h := mean_lt hn he θ φ hp
  obtain ⟨t,ht⟩ := shift_cost hn he θ (by linarith [energy_nn φ])
  exact ⟨t, by linarith⟩

end Halfspace.Y.Matching
