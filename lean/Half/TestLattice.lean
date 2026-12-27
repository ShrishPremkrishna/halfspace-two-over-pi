import Half.TestNormalize

/-! # Nearest multiples of π for shifted cosine products

Positive products select the even lattice. Its squared lengths are
even, and the vectors of squared length two are exactly signed pairs.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ}

def nearest (b : Fin n → ℝ) : Fin n → ℤ := fun i => round (b i / π)
def distanceSq (b : Fin n → ℝ) :=
  dot (b - π • vec (nearest b)) (b - π • vec (nearest b))

lemma distance_eq (b : Fin n → ℝ) : distanceSq b = ∑ i, dpi (b i)^2 := by
  simp only [distanceSq,dot_self_eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vec,nearest,dpi,sq_abs]

lemma distance_bound (b : Fin n → ℝ) : |phi b| ≤ exp (-(distanceSq b)/2) := by
  rw [distance_eq]
  exact partial_gaussian b (fun i => dpi (b i)^2) univ (fun _ => abs_cos_le _)

private lemma cos_parity (x : ℝ) :
    |cos x| = (-1:ℝ)^((round (x/π)).natAbs^2) * cos x := by
  rw [abs_cos_dpi,dpi,cos_abs,mul_comm π,cos_sub_int_mul_pi]
  simp only [neg_one_zpow_eq_ite,neg_one_pow_eq_ite,sq,Nat.even_mul,or_self,Int.natAbs_even]

theorem nearest_even (b : Fin n → ℝ) (hp : 0 < phi b) :
    ∃ j : ℕ, mass (nearest b) = (2:ℝ)*j := by
  let m := nearest b
  let q := ∑ i, (m i).natAbs^2
  have he : |phi b| = (-1:ℝ)^q * phi b := by
    unfold phi
    rw [abs_prod]
    simp only [cos_parity,prod_mul_distrib,prod_pow_eq_pow_sum]
    rfl
  have hq : Even q := by
    by_contra hn
    rw [abs_of_pos hp,neg_one_pow_eq_ite,ite_eq_right hn] at he
    linarith
  have hm : mass m = (q : ℝ) := by
    rw [mass,dot_self_eq]
    unfold q
    push_cast
    simp [vec]
  obtain ⟨j,hj⟩ := hq
  refine ⟨j,hm.trans ?_⟩
  rw [hj,Nat.cast_add,two_mul]

lemma mass_two_pair (hk : mass k = 2) : IsPair (vec k) := by
  have hsum : ∑ i, k i ^ 2 = (2:ℤ) := by
    rw [mass,dot_self_eq] at hk
    unfold vec at hk
    exact_mod_cast hk
  have hi (i : Fin n) (h : k i ≠ 0) : k i = 1 ∨ k i = -1 := by
    have hle : k i ^ 2 ≤ (2:ℤ) := hsum ▸
      single_le_sum (f := fun j => k j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have h₁ : -2 < k i := by nlinarith
    have h₂ : k i < 2 := by nlinarith
    omega
  let S := univ.filter fun i => k i ≠ 0
  have hs : S.card = 2 := by
    have h : (S.card:ℤ) = ∑ i ∈ S, k i ^ 2 := by
      calc
        _ = ∑ _i ∈ S, (1:ℤ) := by simp
        _ = _ := by
          apply sum_congr rfl
          intro l hl
          rcases hi l (mem_filter.mp hl).2 with h|h <;> norm_num [h]
    have hh : (S.card:ℤ) = 2 := by
      rw [h,← hsum]
      exact sum_subset (filter_subset _ _) fun i _ hn => by simp [S] at hn; simp [hn]
    exact_mod_cast hh
  obtain ⟨i,j,hij,hs'⟩ := card_eq_two.mp hs
  have h (l : Fin n) : k l ≠ 0 ↔ l = i ∨ l = j := by
    simpa [S] using (show l ∈ S ↔ l ∈ ({i,j} : Finset _) by rw [hs'])
  have hi' (l : Fin n) (hl : k l ≠ 0) : vec k l = 1 ∨ vec k l = -1 := by
    unfold vec; exact_mod_cast hi l hl
  refine ⟨i,j,vec k i,vec k j,hij,hi' _ ((h i).mpr (.inl rfl)),
    hi' _ ((h j).mpr (.inr rfl)),?_⟩
  funext l
  by_cases h₁ : l = i
  · simp [h₁,hij]
  by_cases h₂ : l = j
  · simp [h₂,hij.symm]
  have hz : k l = 0 := by by_contra hn; exact (h l).mp hn |>.elim h₁ h₂
  simp [h₁,h₂,vec,hz]

end
end Halfspace.Two.Test
