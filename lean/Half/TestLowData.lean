import Half.TestLongArc

/-! # Geometry and cutoffs for the low-ratio range -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b l : ℝ}

structure LowData (k : Fin n → ℤ) (b l : ℝ) : Prop where
  even : EvenForm k
  large : 400 ≤ mass k
  three : 3 ≤ b
  bound : ∀ i, |vec k i| ≤ b
  attains : ∃ i, |vec k i| = b
  fourth : (∑ i, vec k i ^ 4) = (1+l)*mass k
  ratio : l ≤ 1.1

lemma int_sq_gap (x : ℤ) : (x:ℝ)^2 ≤ (x:ℝ)^4 := by
  by_cases hx : x = 0
  · simp [hx]
  have hh : 1 ≤ |(x:ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have h := pow_le_pow_left₀ zero_le_one hh 2
  rw [one_pow,sq_abs] at h
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (x:ℝ))]

lemma count_ones (k : Fin n → ℤ) :
    4*mass k - (∑ i, vec k i ^ 4) ≤ 3*((ones k).card:ℝ) := by
  have h (i : Fin n) : 4*vec k i ^ 2 - vec k i ^ 4 ≤
      if (k i).natAbs = 1 then (3:ℝ) else 0 := by
    split
    · next hi =>
      have hh : |vec k i| = 1 := by simpa [vec] using
        (show ((k i).natAbs:ℝ) = 1 by exact_mod_cast hi)
      rw [← sq_abs,← Even.pow_abs (by decide : Even (4:ℕ)),hh]
      norm_num
    · next hi =>
      by_cases hz : k i = 0
      · simp [vec,hz]
      have hh : 2 ≤ |vec k i| := by
        simpa [vec] using (show (2:ℝ) ≤ (k i).natAbs by exact_mod_cast (show 2 ≤ (k i).natAbs by omega))
      have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 2
      rw [sq_abs] at hs
      linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (vec k i))]
  have he := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib,← mul_sum,← dot_self_eq,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ 3] at he
  exact he

namespace LowData
variable (h : LowData k b l)
include h

lemma pos : 0 < mass k := by linarith only [h.large]

lemma excess : b^4-b^2 ≤ l*mass k := by
  obtain ⟨i,hi⟩ := h.attains
  have hs := single_le_sum (f := fun j => vec k j ^ 4 - vec k j ^ 2)
    (fun j _ => sub_nonneg.mpr (int_sq_gap (k j))) (mem_univ i)
  rw [sum_sub_distrib,h.fourth,← dot_self_eq] at hs
  rw [← hi,Even.pow_abs (by decide : Even (4:ℕ)),sq_abs]
  unfold mass at *
  linarith only [hs]

lemma nonneg : 0 ≤ l := by
  apply nonneg_of_mul_nonneg_left _ h.pos
  refine le_trans ?_ h.excess
  have hb : 1 ≤ b^2 := by nlinarith only [h.three]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg b)]

lemma small : b^2 ≤ 0.054*mass k := by
  by_contra! hh
  have he := h.excess.trans (mul_le_mul_of_nonneg_right h.ratio h.pos.le)
  have ha : 0 < b^2 + 0.054*mass k - 1 := by linarith only [h.large,sq_nonneg b]
  linarith only [he,mul_pos (sub_pos.mpr hh) ha,
    mul_le_mul_of_nonneg_left h.large h.pos.le,h.pos]

lemma frequent : 0.63*mass k ≤ ((ones k).card:ℝ) := by
  have he := count_ones k
  rw [h.fourth] at he
  linarith only [he,mul_le_mul_of_nonneg_right h.ratio h.pos.le,h.pos]

lemma geometry : LightGeometry k (b^2/mass k) ((1+l)/mass k) := by
  have hp := h.pos
  refine ⟨by linarith only [h.large],?_,?_,?_,by positivity,?_,?_⟩
  · intro i
    rw [div_mul_cancel₀ _ hp.ne',← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2
  · rw [h.fourth,sq,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  · exact le_trans (by linarith only [hp]) h.frequent
  · rw [div_le_iff₀ hp]
    linarith only [hp,h.small]
  exact div_nonneg (by linarith only [h.nonneg]) hp.le

lemma cutoff :
    5.3 ≤ 1.57/b*(0.79*√(mass k)) ∧ √(mass k) ≤ (1.57/b*(0.79*√(mass k)))^2 := by
  have hb : 0 < b := by linarith only [h.three]
  have hp := h.pos
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,div_pow,mul_pow,sq_sqrt hp.le]
    field_simp
    linarith only [h.small,hp]
  have hs : b^2 ≤ 1.5*√(mass k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hp.le]
    linarith only [h.excess,h.small,mul_le_mul_of_nonneg_right h.ratio hp.le,hp]
  rw [mul_pow,div_pow,mul_pow,sq_sqrt hp.le]
  field_simp
  have hh := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (mass k))
  rw [mul_assoc,mul_self_sqrt hp.le] at hh
  linarith only [hh,hp]

end LowData
end
end Halfspace.Two.Test
