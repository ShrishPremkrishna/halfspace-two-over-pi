import Half.MarkedEnergy

/-! # Matched energy tests

Use any random permutation of any list, with independent signs already
integrated out. The inequality also covers zero residual energy. -/
namespace Halfspace.Two
open Finset Real Y.Matching
noncomputable section
variable {n : ℕ}

theorem avg_reserve (u Y : Perm n → ℝ) (hy : ∀ σ, 0 ≤ Y σ)
    {U : ℝ} (hu : avg (fun σ => √(u σ^2 + Y σ)) ≤ √2 * U) :
    avg Y ^ 3 ≤ (2*U^2 - avg u^2) * avg (fun σ => Y σ^2) := by
  let N := (Fintype.card (Perm n) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  let V := ∑ σ, Y σ^2
  let W := ∑ σ, √(u σ^2 + Y σ)
  have hw : W ≤ √2 * U * N := (div_le_iff₀ hn).mp hu
  have hw' := pow_le_pow_left₀ (show 0 ≤ W by unfold W; positivity) hw 2
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hw'
  have hr := (reserve_component u Y hy).trans hw'
  have hs : (∑ σ, Y σ)^3 ≤ (2*U^2*N^2 - (∑ σ, u σ)^2)*V := by
    rcases (show 0 ≤ V by unfold V; positivity).eq_or_lt with h|h
    · have h0 := matched_holder Y hy
      change _ ≤ _ * V at h0
      rw [← h,mul_zero] at h0 ⊢
      exact h0
    exact (div_le_iff₀ h).mp (le_sub_iff_add_le'.mpr hr)
  change ((∑ σ, Y σ)/N)^3 ≤ (2*U^2-((∑ σ, u σ)/N)^2)*(V/N)
  field_simp
  linarith only [hs]

/-- Remove the cubic power sum by centering the squares first. -/
lemma cubic_cs (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (hn : 0 < n) :
    (∑ i, a i^3)^2 ≤ dot a a * ((∑ i, a i^4) - dot a a ^ 2 / n) := by
  let b := fun i => a i^2
  have he : (∑ i, a i * G.centered b i) = ∑ i, a i^3 := by
    simp only [G.centered,mul_sub,sum_sub_distrib,← sum_mul,ha,zero_mul,sub_zero]
    exact sum_congr rfl fun i _ => by unfold b; ring
  have h := sum_mul_sq_le_sq_mul_sq univ a (G.centered b)
  rw [he, ← dot_self_eq, ← dot_self_eq, G.centered_norm hn] at h
  have hb : dot b b = ∑ i, a i^4 := by
    rw [dot_self_eq]
    exact sum_congr rfl fun i _ => by unfold b; ring
  rw [hb, G.μ, show (∑ i, b i) = dot a a from (dot_self_eq _).symm,
    show (n:ℝ) * (dot a a / n)^2 = dot a a ^ 2 / n by field_simp] at h
  exact h

lemma cubic_absorb {m A P Q γ : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hγ : 0 < γ)
    (hp : P^2 ≤ A * (Q - A^2/m)) (x : ℝ) :
    x*P - γ*Q ≤ x^2*A/(4*γ) - γ*A^2/m := by
  rcases hA.eq_or_lt with h|h
  · rw [← h,zero_mul] at hp
    have hp' : P = 0 := by nlinarith
    rw [hp',← h]
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hγ.le (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < 4*γ*A by positivity)
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*γ^2 by positivity)
  rw [show 4*γ*A*(x^2*A/(4*γ)-γ*A^2/m) =
    x^2*A^2 - 4*γ^2*A*(A^2/m) by
      rw [mul_sub, mul_right_comm (4*γ) A, mul_div_cancel₀ _ (by positivity : 4*γ ≠ 0)]
      ring]
  linarith only [hh,sq_nonneg (x*A-2*γ*P)]

end
end Halfspace.Two
