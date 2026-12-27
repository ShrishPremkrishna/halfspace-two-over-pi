import Half.MixedSupport

/-! # Sampling without replacement, with marked positions

Fix any set of positions in a random permutation. Summing over the
remaining positions gives the conditional first moment, and applying
the same identity twice gives the conditional product moment. -/

namespace Halfspace.Two
open Finset Y.Matching
noncomputable section
variable {n : ℕ}

/-- A statistic that only sees the positions in s. -/
def Sees (s : Finset (Fin n)) (f : Perm n → ℝ) :=
  ∀ σ τ : Perm n, (∀ i ∈ s, σ i = τ i) → f σ = f τ

lemma draw_one (s : Finset (Fin n)) (f : Perm n → ℝ) (hf : Sees s f)
    {j : Fin n} (hj : j ∉ s) (v : Fin n → ℝ) :
    ((n:ℝ) - s.card) * avg (fun σ => f σ * v (σ j)) =
      avg (fun σ => f σ * ((∑ i, v i) - ∑ i ∈ s, v (σ i))) := by
  have he (k : Fin n) (hk : k ∈ sᶜ) :
      avg (fun σ => f σ * v (σ k)) = avg (fun σ => f σ * v (σ j)) := by
    rw [← avg_perm (Equiv.swap j k) (fun σ => f σ * v (σ j))]
    apply avg_congr
    intro σ
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    rw [hf σ ((Equiv.swap j k).trans σ) (by
      intro i hi
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
        (show i ≠ j by rintro rfl; contradiction)
        (show i ≠ k by rintro rfl; exact mem_compl.mp hk hi)])]
  have hs (σ : Perm n) : (∑ i, v i) - ∑ i ∈ s, v (σ i) = ∑ i ∈ sᶜ, v (σ i) := by
    rw [← Equiv.sum_comp σ v, ← sum_add_sum_compl s, add_sub_cancel_left]
  simp only [hs, mul_sum, avg_sum]
  rw [sum_congr rfl he, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by simpa using card_le_univ s)]

/-- Two unmarked positions. No assumption of centering or positivity. -/
lemma draw_two (s : Finset (Fin n)) (f : Perm n → ℝ) (hf : Sees s f)
    {j k : Fin n} (hj : j ∉ s) (hk : k ∉ s) (hjk : j ≠ k) (v : Fin n → ℝ) :
    ((n:ℝ)-s.card)*((n:ℝ)-s.card-1) *
        avg (fun σ => f σ * (v (σ j) * v (σ k))) =
      avg (fun σ => f σ * (((∑ i, v i) - ∑ i ∈ s, v (σ i))^2 -
        ((∑ i, v i^2) - ∑ i ∈ s, v (σ i)^2))) := by
  let t := fun σ : Perm n => (∑ i, v i) - ∑ i ∈ s, v (σ i)
  have ht : Sees s (fun σ => f σ * t σ) := by
    intro σ τ he
    simp only [t,hf σ τ he,sum_congr (s₁ := s) rfl (fun i hi => congrArg v (he i hi))]
  have hu : Sees (insert j s) (fun σ => f σ * v (σ j)) := by
    intro σ τ he
    dsimp only
    rw [hf σ τ (fun i hi => he i (mem_insert_of_mem hi)), he j (mem_insert_self _ _)]
  have h₁ := draw_one _ _ hu (j := k) (by simp [hk,hjk.symm]) v
  rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, ← sub_sub] at h₁
  have he (σ : Perm n) : f σ * v (σ j) *
      ((∑ i, v i) - ∑ i ∈ insert j s, v (σ i)) =
      f σ * t σ * v (σ j) - f σ * v (σ j)^2 := by
    rw [sum_insert hj]; unfold t; ring
  simp only [he,avg_sub,mul_assoc (f _) (v _) (v _)] at h₁
  rw [mul_assoc, h₁, mul_sub, draw_one _ _ ht hj v, draw_one _ _ hf hj (fun i => v i^2),
    ← avg_sub]
  apply avg_congr
  intro σ
  unfold t
  ring

/-- Ordered-pair monomials in units of 1/(n(n-1)). -/
lemma draw_prod {i j : Fin n} (hij : i ≠ j) (u v : Fin n → ℝ) :
    (n:ℝ)*(n-1) * avg (fun σ => u (σ i)*v (σ j)) =
      (∑ l, u l)*(∑ l, v l) - ∑ l, u l*v l := by
  have hf : Sees {i} (fun σ => u (σ i)) := fun σ τ h => congrArg u (h i (by simp))
  have he := draw_one _ _ hf (j := j) (by simp [hij.symm]) v
  simp only [card_singleton,Nat.cast_one,sum_singleton,mul_sub,avg_sub,avg_mul'] at he
  rw [mul_assoc, he, G.avg_coord u i, G.avg_coord (fun l => u l*v l) i, G.μ, G.μ]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  field_simp

end
end Halfspace.Two
