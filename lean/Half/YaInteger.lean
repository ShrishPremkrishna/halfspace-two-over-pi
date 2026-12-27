import Half.YaParity

/-! # Centering an integer list and bounding the loss in its squared length -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {l : Fin n → ℤ} {k : Fin q → ℤ}

def energy (l : Fin n → ℤ) : ℝ := ∑ i, (l i : ℝ) ^ 2

lemma energy_nn (l : Fin n → ℤ) : 0 ≤ energy l := sum_nonneg fun _ _ => sq_nonneg _

lemma energy_dot (l : Fin n → ℤ) : energy l = dot (liftZ l) (liftZ l) := (dot_self_eq _).symm

lemma energy_ge (l : Fin n → ℤ) : |∑ i, (l i : ℝ)| ≤ energy l := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rcases eq_or_ne (l i) 0 with h | h
  · simp [h]
  have h1 : 1 ≤ |(l i : ℝ)| := by exact_mod_cast Int.one_le_abs h
  rw [← sq_abs (l i : ℝ)]
  nlinarith

lemma energy_gap (l : Fin n → ℤ) : energy l = 0 ∨ 1 ≤ energy l := by
  have hn : 0 ≤ ∑ i, l i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have he : ∑ i, l i ^ 2 = 0 ∨ 1 ≤ ∑ i, l i ^ 2 := by omega
  unfold energy
  exact_mod_cast he

lemma energy_parity (l : Fin n → ℤ) : Even ((∑ i, l i ^ 2) - ∑ i, l i) := by
  rw [← sum_sub_distrib]
  apply Finset.even_sum
  intro i _
  rw [show l i ^ 2 - l i = l i * (l i - 1) by ring]
  rcases Int.even_or_odd (l i) with he | ho
  · exact he.mul_right _
  · obtain ⟨m, hm⟩ := ho
    exact Even.mul_left (show Even (l i - 1) from ⟨m, by omega⟩) _

lemma total_cases (h : Even ((∑ i, l i) + ∑ i, k i)) :
    energy l + energy k = 0 ∨ energy l + energy k = 2 ∨ 4 ≤ energy l + energy k := by
  have he : Even ((∑ i, l i ^ 2) + ∑ i, k i ^ 2) := by
    have h1 := ((energy_parity l).add (energy_parity k)).add h
    convert h1 using 1
    ring
  obtain ⟨m, hm⟩ := he
  have h0 : 0 ≤ (∑ i, l i ^ 2) + ∑ i, k i ^ 2 :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : (∑ i, l i ^ 2) + (∑ i, k i ^ 2) = 0 ∨ (∑ i, l i ^ 2) + (∑ i, k i ^ 2) = 2 ∨
      4 ≤ (∑ i, l i ^ 2) + ∑ i, k i ^ 2 := by omega
  unfold energy
  exact_mod_cast h1

lemma recenter (hn : 0 < n) (l : Fin n → ℤ) :
    ∃ l' : Fin n → ℤ, centerZ l' = centerZ l ∧ |∑ i, (l' i : ℝ)| ≤ (n : ℝ) / 2 := by
  let m := round ((∑ i, (l i : ℝ)) / n)
  let l' := fun i => l i - m
  have h0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : ∑ i, (l' i : ℝ) = (∑ i, (l i : ℝ)) - n * (m : ℝ) := by
    simp [l', sum_sub_distrib]
  refine ⟨l', ?_, ?_⟩
  · funext i
    unfold centerZ
    rw [he, show l' i = l i - m from rfl, Int.cast_sub, sub_div, mul_div_cancel_left₀ _ h0.ne']
    ring
  · rw [he, show (∑ i, (l i : ℝ)) - n * (m : ℝ) =
      n * ((∑ i, (l i : ℝ)) / n - m) by field_simp, abs_mul, abs_of_pos h0]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round _) h0.le).trans_eq (by ring)

lemma projected_energy (hn : 0 < n) (l : Fin n → ℤ) :
    dot (centerZ l) (centerZ l) = energy l - (∑ i, (l i : ℝ)) ^ 2 / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [dot_self_eq]
  simp only [centerZ, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, energy]
  field_simp
  ring

lemma projected_lower (hn : 0 < n) (hl : |∑ i, (l i : ℝ)| ≤ (n : ℝ) / 2)
    {a : ℝ} (ha' : a ≤ n / 2) (he : a ≤ energy l) :
    a - a ^ 2 / n ≤ dot (centerZ l) (centerZ l) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [projected_energy hn, ← sq_abs (∑ i, (l i : ℝ))]
  set s := |∑ i, (l i : ℝ)|
  have hs : 0 ≤ s := abs_nonneg _
  have hs' : s ≤ energy l := energy_ge l
  rcases le_total s a with h | h
  · exact sub_le_sub he (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs h 2) hn'.le)
  · field_simp
    linarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (n : ℝ) - s - a by linarith),
      mul_le_mul_of_nonneg_left hs' hn'.le]

end
end Halfspace.Y
