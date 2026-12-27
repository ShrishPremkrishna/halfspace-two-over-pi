import Half.TestEndSum

/-! # Uniform floor on the last quarter when there are 24 odd weights -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {u : ℝ}

lemma odds_defect (m : ℤ) :
    (if m%2 = 1 then (45:ℝ) else 0) - (if m.natAbs = 1 then 48 else 0) ≤
      (m:ℝ)^4-4*(m:ℝ)^2 := by
  by_cases he : m.natAbs = 1
  · have hh : |(m:ℝ)| = 1 := by simpa using (show (m.natAbs:ℝ) = 1 by exact_mod_cast he)
    rw [ite_eq_left he,← Even.pow_abs (by decide : Even (4:ℕ)),← sq_abs,hh]
    split <;> norm_num
  rw [ite_eq_right he]
  split
  · next ho =>
    have hh : 3 ≤ |(m:ℝ)| := by
      simpa using (show (3:ℝ) ≤ m.natAbs by exact_mod_cast (show 3 ≤ m.natAbs by omega))
    have hs := pow_le_pow_left₀ (by norm_num) hh 2
    rw [sq_abs] at hs
    nlinarith only [hs]
  by_cases hz : m = 0
  · simp [hz]
  have hh : 2 ≤ |(m:ℝ)| := by
    simpa using (show (2:ℝ) ≤ m.natAbs by exact_mod_cast (show 2 ≤ m.natAbs by omega))
  have hs := pow_le_pow_left₀ (by norm_num) hh 2
  rw [sq_abs] at hs
  nlinarith only [hs]

lemma many_ones (hq : 24 ≤ odds k) (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k)
    (hd : mass k ≤ 1200) : 18 ≤ (ones k).card := by
  have he := sum_le_sum (s := univ) fun i _ => odds_defect (k i)
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    sum_sub_distrib,← mul_sum] at he
  change (odds k:ℝ)*45 - ((ones k).card:ℝ)*48 ≤ (∑ i, vec k i^4)-4*∑ i, vec k i^2 at he
  rw [← dot_self_eq] at he
  have ho : (24:ℝ) ≤ odds k := by exact_mod_cast hq
  have hh : (17:ℝ) < (ones k).card := by unfold mass at *; linarith
  exact Nat.succ_le_of_lt (by exact_mod_cast hh : 17 < (ones k).card)

lemma end_small (hu : 0 ≤ u) (ht : u ≤ π/4)
    (hd : 162 ≤ mass k) (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k)
    (hn : 18 ≤ (ones k).card) : 36 ≤ distanceSq ((π/2-u) • vec k) := by
  have hi (i) (hh : i ∈ ones k) : k i%2 = 1 ∧ |vec k i| = 1 := by
    have h := (mem_filter.mp hh).2
    exact ⟨by omega,by simpa [vec] using (show ((k i).natAbs:ℝ) = 1 by exact_mod_cast h)⟩
  have he := reflected_sum hu (by norm_num : (1:ℝ) < 9) (reflect_two hu ht)
    (ones k) fun i h => (hi i h).1
  rw [sum_congr rfl fun i h => (hi i h).2,sum_const,nsmul_eq_mul,mul_one] at he
  have hh : 0 ≤ π^2/4 - π*u := by linarith only [mul_le_mul_of_nonneg_left ht pi_pos.le]
  have h₀ : (18:ℝ) ≤ (ones k).card := by exact_mod_cast hn
  have hπ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) (by linarith [pi_gt_d4] : 3.14 ≤ π) 2
  linarith only [he,mul_le_mul_of_nonneg_right h₀ hh,hπ,sq_nonneg (10.8*u-π),
    mul_le_mul_of_nonneg_right hr (sq_nonneg u),mul_le_mul_of_nonneg_right hd (sq_nonneg u)]

lemma odd_selection (hd : 1200 ≤ mass k) (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k)
    (S : Finset (Fin n)) (hs : S.card = 24) :
    (∑ i ∈ S, |vec k i|)^2 ≤ 7*mass k := by
  have h₁ := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |vec k i|)
  have h₂ := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => vec k i ^ 2)
  have hh : ∑ i ∈ S, vec k i ^ 4 ≤ 4.2*mass k :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity)).trans hr
  simp only [one_mul,one_pow,sq_abs,← pow_mul,sum_const,nsmul_eq_mul,mul_one,hs] at h₁ h₂
  norm_num at h₁ h₂
  refine h₁.trans ?_
  apply le_of_sq_le_sq _ (by linarith)
  linarith only [hh,h₂,mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ mass k),hd]

lemma end_large (hu : 0 ≤ u) (ht : u ≤ π/12) (hd : 1200 ≤ mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k) (hq : 24 ≤ odds k) :
    36 ≤ distanceSq ((π/2-u) • vec k) := by
  obtain ⟨S,ho,hs⟩ := exists_subset_card_eq
    (show 24 ≤ (univ.filter fun i => k i%2 = 1).card from hq)
  have he := reflected_sum hu (by norm_num : (1:ℝ) < 25) (reflect_four hu ht)
    S (fun i h => (mem_filter.mp (ho h)).2)
  rw [hs] at he
  norm_num at he
  have hπ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) (by linarith [pi_gt_d4] : 3.14 ≤ π) 2
  have hm := mul_le_mul_of_nonneg_right (odd_selection hd hr S hs) (sq_nonneg u)
  linarith only [hπ,he,hm,sq_nonneg (4.1*π-u*(∑ i ∈ S, |vec k i|)),
    mul_le_mul_of_nonneg_right hr (sq_nonneg u),mul_le_mul_of_nonneg_right hd (sq_nonneg u),
    sq_nonneg u]

theorem end_floor (hu : 0 ≤ u) (ht : u ≤ π/4) (hd : 162 ≤ mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k) (hq : 24 ≤ odds k) :
    36 ≤ distanceSq ((π/2-u) • vec k) := by
  rcases le_total (mass k) 1200 with hm|hm
  · exact end_small hu ht hd hr (many_ones hq hr hm)
  rcases le_total u (π/12) with ha|ha
  · exact end_large hu ha hm hr hq
  refine le_trans ?_ (quarter_last hu ht hr)
  have he : 0.25 ≤ u := by linarith [pi_gt_three]
  have hh := mul_le_mul hm (pow_le_pow_left₀ (by norm_num) he 2)
    (sq_nonneg _) (by linarith)
  linarith only [hh]

end
end Halfspace.Two.Test
