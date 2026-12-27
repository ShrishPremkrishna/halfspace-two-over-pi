import Half.TestTwoSize
import Half.TestTwoTable
import Half.TestMergeBudget

/-! # A single projection price for the merged shift -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b : Fin n → ℝ} {R : ℝ}

lemma half_unit (hq : odds k = 0) : unitBlock k = unitBlock (halfBlock k) := by
  have hs : √(mass k) = 2*√(mass (halfBlock k)) := by
    rw [half_mass hq,sqrt_mul (by norm_num),show √(4:ℝ) = 2 by norm_num]
  change (√(mass k))⁻¹ • vec k = (√(mass (halfBlock k)))⁻¹ • vec (halfBlock k)
  rw [hs,half_vec hq,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ (by norm_num),mul_one]

lemma twos_count (k : Fin n → ℤ) :
    16*mass k - (∑ i, vec k i ^ 4) - (odds k:ℝ)*64 ≤
      ((univ.filter fun i => (k i).natAbs = 2).card:ℝ)*48 := by
  have he (m : ℤ) : 16*(m:ℝ)^2-(m:ℝ)^4-(if m%2 = 1 then 64 else 0) ≤
      if m.natAbs = 2 then (48:ℝ) else 0 := by
    by_cases hm : m.natAbs = 2
    · rcases (show m = 2 ∨ m = -2 by omega) with rfl|rfl <;> norm_num
    rw [ite_eq_right hm]
    split
    · linarith only [sq_nonneg ((m:ℝ)^2-8)]
    next hh =>
      by_cases hz : m = 0
      · simp [hz]
      have hs : 4 ≤ |(m:ℝ)| := by
        simpa using (show (4:ℝ) ≤ m.natAbs by exact_mod_cast (show 4 ≤ m.natAbs by omega))
      have hu := pow_le_pow_left₀ (by norm_num) hs 2
      rw [sq_abs] at hu
      linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (m:ℝ))]
  have ht := sum_le_sum (s := univ) fun i _ => he (k i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_filter,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  rw [mass,dot_self_eq]
  exact ht

namespace OddPair
variable (a : OddPair k b) (h : SparseData k R 800 2)
include a h

lemma half_ones : 0.76^2*mass (halfBlock (a.merge k)) ≤
    ((ones (halfBlock (a.merge k))).card:ℝ) := by
  have he : (univ.filter fun i => (k i).natAbs = 2) ⊆ ones (halfBlock (a.merge k)) := by
    intro i hi
    have ht := (mem_filter.mp hi).2
    have h₁ : i ≠ a.i := by intro hn; subst i; have := a.odd_i; omega
    have h₂ : i ≠ a.j := by intro hn; subst i; have := a.odd_j; omega
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [halfBlock,PairData.merge,ite_eq_right h₁,ite_eq_right h₂,
      add_zero,mul_zero,sub_zero]
    omega
  have hh := (show ((univ.filter fun i => (k i).natAbs = 2).card:ℝ) ≤
      ((ones (halfBlock (a.merge k))).card:ℝ) by exact_mod_cast card_le_card he)
  linarith only [hh,h.few,twos_count k,h.cutoff,h.fourth,
    mul_le_mul_of_nonneg_right h.hi h.pos.le,(a.merged_mass h).2,half_mass a.merged_even]

lemma merged_price : PriceCap (unitBlock (halfBlock (a.merge k))) 2 0.75 := by
  let p := 0.235*√(mass k)
  have hn := h.pos
  have hd : 28 ≤ √(mass k) := (le_sqrt (by norm_num) hn.le).mpr (by linarith only [h.cutoff])
  have hu : (∑ i, vec k i ^ 4)-mass k ≤ 3*(p^4-p^2) := by
    unfold p
    rw [mul_pow,mul_pow,sq_sqrt hn.le,
      show √(mass k)^4 = mass k^2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hn.le]]
    linarith only [h.fourth,mul_le_mul_of_nonneg_right h.hi hn.le,
      mul_le_mul_of_nonneg_left h.cutoff hn.le,hn]
  obtain ⟨q,hb⟩ := tangent_budget (by unfold p; linarith only [hd] : 1 ≤ p) hu
  have hq : 0 ≤ q := by linarith only [hb.lower,hb.pos]
  have hl : 3*p ≤ 0.75*√(mass (a.merge k)) := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold p
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt hn.le,sq_sqrt (a.merged_pos h).le]
    linarith only [(a.merged_mass h).1,hn]
  rw [← half_unit a.merged_even]
  refine raw_price (a.merged_pos h) hq (by norm_num) ?_ ?_
  · intro i
    by_cases hi : i = a.i
    · subst i
      refine (a.new_i k).trans (le_trans ?_ (by linarith only [hb.lower] : 2.25*p ≤ 3*q))
      apply le_of_sq_le_sq _ (by unfold p; positivity)
      unfold p
      rw [mul_pow,mul_pow,sq_sqrt hn.le]
      linarith only [a.pair_sum h,hn]
    by_cases hj : i = a.j
    · subst i; rw [a.vec_merge,a.at_j,abs_zero]; positivity
    rw [show vec (a.merge k) i = vec k i by simp [vec,PairData.merge,hi,hj]]
    exact hb.max (by norm_num) _
  rw [a.merge_sum k (threshCost q) (by simp [threshCost,hq])]
  have ht : threshCost q (vec (a.merge k) a.i) ≤
      threshCost q (vec k a.i)+threshCost q (vec k a.j)+q := by
    unfold threshCost
    apply max_le
    · exact add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) hq
    linarith only [a.new_i k,le_max_right (0:ℝ) (|vec k a.i|-q),
      le_max_right (0:ℝ) (|vec k a.j|-q)]
  linarith only [hb.total,ht,hl]

lemma merged_shift {v : Fin n → ℝ} (ho : dot (vec (halfBlock (a.merge k))) v = 0)
    (hv : dot v v = 1) : shifted (halfBlock (a.merge k)) v 1.3 ≤ 0.481 := by
  have hp := a.half_pos h
  have hh : 10 ≤ √(mass (halfBlock (a.merge k))) :=
    (le_sqrt (by norm_num) hp.le).mpr
      (by linarith only [h.cutoff,(a.merged_mass h).1,half_mass a.merged_even])
  have hf : Fits (halfBlock (a.merge k)) mergeShift := by
    refine ⟨by unfold endpointX; nlinarith only [hh,pi_gt_three],?_,?_,?_⟩
    · rw [show micro mergeShift.W = 0.76 by norm_num [mergeShift,micro]]
      exact retained_ones hp (a.half_ones h)
    · rw [show micro mergeShift.H = 0.75 by norm_num [mergeShift,micro]]
      exact a.merged_price h
    rw [show micro mergeShift.V = 0.75 by norm_num [mergeShift,micro]]
    exact (a.merged_price h).mono (by norm_num) le_rfl (by norm_num)
  have he := hf.shift mergeShift_entry a.merged_form hp v ho hv (by simp [mergeShift])
  norm_num [micro,mergeShift] at he ⊢
  exact he

end OddPair
end
end Halfspace.Two.Test
