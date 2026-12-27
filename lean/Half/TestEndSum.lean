import Half.TestEndPoint

/-! # Summing the reflected endpoint bounds with selected odd coordinates -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {u t M : ℝ}

lemma reflected_sum (hu : 0 ≤ u) (hM : 1 < M)
    (hs : ∀ m : ℤ, (m:ℝ)^2 < M → u*|(m:ℝ)| ≤ π/2 ∧ (m%2 = 1 → u*|(m:ℝ)| ≤ π/4))
    (S : Finset (Fin n)) (ho : ∀ i ∈ S, k i%2 = 1) :
    ((M*mass k-∑ i, vec k i ^ 4)/(M-1))*u^2 + S.card*(π^2/4) -
      π*u*(∑ i ∈ S, |vec k i|) ≤ distanceSq ((π/2-u) • vec k) := by
  have he (i : Fin n) : baseline M (vec k i)*u^2 +
      (if i ∈ S then π^2/4 - π*u*|vec k i| else 0) ≤ dpi ((π/2-u)*vec k i)^2 := by
    have hh := baseline_reflect (k i) hu hM (hs _)
    split
    · next hi => rw [← add_sub_assoc]; exact odd_extra _ hu hM (ho i hi) hh
    rw [add_zero]
    exact hh
  have h := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_add_distrib,← sum_mul,← sum_filter,show univ.filter (· ∈ S) = S by ext; simp,
    sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  simp only [baseline,← sum_div,sum_sub_distrib,← mul_sum,← dot_self_eq (vec k)] at h
  rw [distance_eq,add_sub_assoc]
  exact h

lemma within_nat {m : ℤ} {j : ℕ} (hm : (m:ℝ)^2 < (j:ℝ)^2) :
    m.natAbs < j := by
  have he : |(m:ℝ)| < (j:ℝ) := by
    rw [← sq_abs] at hm
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hm
  exact_mod_cast (show (m.natAbs:ℝ) < j by simpa using he)

lemma reflect_two (hu : 0 ≤ u) (ht : u ≤ π/4) (m : ℤ) (hm : (m:ℝ)^2 < 9) :
    u*|(m:ℝ)| ≤ π/2 ∧ (m%2 = 1 → u*|(m:ℝ)| ≤ π/4) := by
  have hh := within_nat (j := 3) (by norm_num; exact hm : (m:ℝ)^2 < ((3:ℕ):ℝ)^2)
  have he : |(m:ℝ)| ≤ 2 := by
    simpa using (show (m.natAbs:ℝ) ≤ 2 by exact_mod_cast (show m.natAbs ≤ 2 by omega))
  refine ⟨by linarith only [ht,mul_le_mul_of_nonneg_left he hu],fun ho => ?_⟩
  have hi : |(m:ℝ)| ≤ 1 := by
    simpa using (show (m.natAbs:ℝ) ≤ 1 by exact_mod_cast (show m.natAbs ≤ 1 by omega))
  exact (mul_le_of_le_one_right hu hi).trans ht

lemma reflect_four (hu : 0 ≤ u) (ht : u ≤ π/12) (m : ℤ) (hm : (m:ℝ)^2 < 25) :
    u*|(m:ℝ)| ≤ π/2 ∧ (m%2 = 1 → u*|(m:ℝ)| ≤ π/4) := by
  have hh := within_nat (j := 5) (by norm_num; exact hm : (m:ℝ)^2 < ((5:ℕ):ℝ)^2)
  have he : |(m:ℝ)| ≤ 4 := by
    simpa using (show (m.natAbs:ℝ) ≤ 4 by exact_mod_cast (show m.natAbs ≤ 4 by omega))
  refine ⟨by linarith only [ht,hu,mul_le_mul_of_nonneg_left he hu],fun ho => ?_⟩
  have hi : |(m:ℝ)| ≤ 3 := by
    simpa using (show (m.natAbs:ℝ) ≤ 3 by exact_mod_cast (show m.natAbs ≤ 3 by omega))
  linarith only [ht,mul_le_mul_of_nonneg_left hi hu]

lemma quarter_first (ht : 0 ≤ t) (hu : t ≤ π/4)
    (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k) :
    0.6*mass k*t^2 ≤ distanceSq (t • vec k) := by
  have he (i : Fin n) : baseline 9 (vec k i)*t^2 ≤ dpi (t*vec k i)^2 := by
    rcases lt_or_ge (vec k i ^ 2) 9 with h|h
    · have hs := (reflect_two ht hu (k i) h).1
      have hh := dpi_small (t := t*vec k i) (by rw [abs_mul,abs_of_nonneg ht]; exact hs)
      have hp := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs,mul_pow] at hp
      have hl : baseline 9 (vec k i) ≤ vec k i ^ 2 := baseline_le (k i) (by norm_num)
      linarith only [hp,mul_le_mul_of_nonneg_right hl (sq_nonneg t)]
    exact (mul_nonpos_of_nonpos_of_nonneg (baseline_zero (k i) (by norm_num) h)
      (sq_nonneg _)).trans (sq_nonneg _)
  rw [distance_eq]
  refine le_trans ?_ (sum_le_sum fun i _ => he i)
  simp only [baseline,← sum_mul,← sum_div,sum_sub_distrib,← mul_sum,← dot_self_eq]
  unfold mass at *
  linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg t)]

lemma quarter_last (hu : 0 ≤ u) (ht : u ≤ π/4)
    (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k) :
    0.6*mass k*u^2 ≤ distanceSq ((π/2-u) • vec k) := by
  have he := reflected_sum (k := k) hu (by norm_num : (1:ℝ) < 9) (reflect_two hu ht) ∅ (by simp)
  simp only [card_empty,Nat.cast_zero,zero_mul,add_zero,sum_empty,mul_zero,sub_zero] at he
  linarith only [he,mul_le_mul_of_nonneg_right hr (sq_nonneg u)]

end
end Halfspace.Two.Test
