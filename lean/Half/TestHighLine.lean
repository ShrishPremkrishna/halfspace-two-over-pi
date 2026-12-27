import Half.TestHighDrift

/-! # Supporting lines for the physical middle arc

A nonnegative price B charges each unit of fourth moment. Only the
first three nonzero weights need individual distance estimates.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {x y a b r p m t : ℝ}

lemma dpi_three_way (u : ℝ) (ha : a ≤ |u|) (hb : a ≤ 2*π-|u|)
    (hc : a ≤ π-|u| ∨ a ≤ |u|-π) : a ≤ dpi u := by
  let j := round (u/π)
  change a ≤ |u-π*j|
  by_cases h : j = 0
  · simpa [h]
  have h₁ := abs_sub_abs_le_abs_sub u (π*j)
  have h₂ := abs_sub_abs_le_abs_sub (π*j) u
  rw [abs_sub_comm (π*j)] at h₂
  rw [abs_mul,abs_of_pos pi_pos] at h₁ h₂
  by_cases hj : j.natAbs = 1
  · have he : |(j:ℝ)| = 1 := by simpa using (show (j.natAbs:ℝ) = 1 by exact_mod_cast hj)
    rw [he] at h₁ h₂
    rcases hc with hc|hc <;> linarith
  have he : 2 ≤ |(j:ℝ)| := by
    simpa using (show (2:ℝ) ≤ j.natAbs by exact_mod_cast (show 2 ≤ j.natAbs by omega))
  linarith only [hb,h₂,mul_le_mul_of_nonneg_left he pi_pos.le]

structure Support (x y a b r p m : ℝ) : Prop where
  left : 0.4 ≤ x
  right : y ≤ 1.31
  price : 0 ≤ p
  a₀ : 0 ≤ a
  a₁ : a ≤ 2*x
  a₂ : a ≤ 3.14159-2*y
  b₀ : 0 ≤ b
  b₁ : b ≤ 3*x
  b₂ : b ≤ 3.14159-3*y ∨ b ≤ 3*x-3.14160 ∨ b = 0
  one : m^2+308*p*(r-1) ≤ 308*x^2
  two : 4*(m^2+308*p*(r-4)) ≤ 308*a^2
  three : 9*(m^2+308*p*(r-9)) ≤ 308*b^2
  four : m^2+308*p*(r-16) ≤ 0

namespace Support
variable (h : Support x y a b r p m)
include h

lemma term (ht : t ∈ Set.Icc x y) (w : ℤ) :
    (m^2+308*p*r)*(w:ℝ)^2 - 308*p*(w:ℝ)^4 ≤ 308*dpi (t*w)^2 := by
  have hl := h.left.trans ht.1
  have hu := ht.2.trans h.right
  have hp : 0 ≤ t := by linarith
  have hw : |(w:ℝ)| = (w.natAbs:ℝ) := by simp
  have hj : |t*w| = t*w.natAbs := by rw [abs_mul,abs_of_nonneg hp,hw]
  rw [← Even.pow_abs (by decide : Even (4:ℕ)),← sq_abs (w:ℝ),hw]
  rcases (show w.natAbs = 0 ∨ w.natAbs = 1 ∨ w.natAbs = 2 ∨ w.natAbs = 3 ∨
      4 ≤ w.natAbs by omega) with h₀|h₁|h₂|h₃|h₄
  · simp [h₀]; positivity
  · rw [h₁] at hj ⊢
    norm_num only [Nat.cast_ofNat,Nat.cast_one,mul_one] at hj ⊢
    have he := dpi_small (t := t*w) (by linarith only [hj,hu,pi_gt_three])
    linarith only [h.one,pow_le_pow_left₀ (by linarith only [h.left] : 0 ≤ x)
      (ht.1.trans (hj.ge.trans he)) 2]
  · rw [h₂] at hj ⊢
    norm_num only [Nat.cast_ofNat,Nat.cast_one,mul_one] at hj ⊢
    have he : a ≤ dpi (t*w) := by
      apply dpi_three_way
      · linarith only [h.a₁,ht.1,hj]
      · linarith only [h.a₂,ht.2,hj,pi_gt_d6]
      left; linarith only [h.a₂,ht.2,hj,pi_gt_d6]
    linarith only [h.two,pow_le_pow_left₀ h.a₀ he 2]
  · rw [h₃] at hj ⊢
    norm_num only [Nat.cast_ofNat,Nat.cast_one,mul_one] at hj ⊢
    have he : b ≤ dpi (t*w) := by
      rcases h.b₂ with hh|hh|hh
      · apply dpi_three_way
        · linarith only [h.b₁,ht.1,hj]
        · linarith only [hh,ht.2,hj,pi_gt_d6]
        left; linarith only [hh,ht.2,hj,pi_gt_d6]
      · apply dpi_three_way
        · linarith only [h.b₁,ht.1,hj]
        · linarith only [hh,ht.1,hu,hj,pi_gt_d6]
        right; linarith only [hh,ht.1,hj,pi_lt_d6]
      rw [hh]; exact dpi_nonneg _
    linarith only [h.three,pow_le_pow_left₀ h.b₀ he 2]
  have hg : (4:ℝ) ≤ w.natAbs := by exact_mod_cast h₄
  have hn := pow_le_pow_left₀ (by norm_num) hg 2
  have hz := mul_nonneg h.price (sub_nonneg.mpr hn)
  linarith only [mul_le_mul_of_nonneg_right h.four (sq_nonneg (w.natAbs:ℝ)),
    mul_nonneg hz (sq_nonneg (w.natAbs:ℝ)),sq_nonneg (dpi (t*w))]

lemma floor (hr : ∑ i, vec k i ^ 4 ≤ r*mass k) (ht : t ∈ Set.Icc x y) :
    m^2*mass k ≤ 308*distanceSq (t • vec k) := by
  have he := sum_le_sum (s := univ) fun i _ => h.term ht (k i)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at he
  rw [distance_eq]
  simp only [Pi.smul_apply,smul_eq_mul,vec,mass,dot_self_eq] at hr ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hr h.price]

end Support
end
end Halfspace.Two.Test
