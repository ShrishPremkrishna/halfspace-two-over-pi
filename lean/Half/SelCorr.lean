import Half.SelWeightUp
import Half.SelExpo

/-! # The signed correction before clipping and the kernel lookup -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma ref_down (j : ℕ) (hj : 0 < j) :
    ((2*E*(D*10000)^2/(piH*j)^2:ℕ):ℝ)/E ≤ reference 1 (j/10000:ℝ) := by
  have hd := dpos
  have he := epos
  have hp := pih_pos
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans ?_
  push_cast
  rw [reference,mul_one]
  refine le_trans (b := 2/((piH:ℝ)/D*(j/10000:ℝ))^2) (le_of_eq ?_)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right pi_bounds.2 (by positivity)) 2))
  field_simp

lemma weight_ceil (j : ℕ) (hj : 0 < j) :
    Sel.weight (j/10000:ℝ) ≤ (ceilQ (E*baseWeight j) Q:ℝ)/E := by
  have he := epos
  have hq := qpos
  refine (baseWeight_up j hj).trans (le_trans ?_
    (div_le_div_of_nonneg_right (le_up _ _) he.le))
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp)

lemma corr_up {s : ℝ} (hs : 0 < s) (hu : π*s ≤ 0.95) {j : ℕ}
    (hj : (j:ℝ)/10000 ≤ s) : correction s/2.8^2 ≤ (corr j:ℝ)/E := by
  have he := epos
  have h₀ : correction s/2.8^2 ≤ (ceilQ (2*E*A) (3*2800^2):ℝ)/E := by
    refine (div_le_div_of_nonneg_right (correction_le hs) (by positivity : 0 ≤ (2.8:ℝ)^2)).trans
      (le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) he.le))
    norm_num [E,A]
  rw [corr]
  dsimp only
  split
  · exact h₀
  next h =>
    have hp := Nat.pos_of_ne_zero (by simpa using h : j ≠ 0)
    rw [Nat.cast_min,← min_div_div_right he.le]
    apply le_min h₀
    have hl := correction_anti (by positivity) hj hu
    have hh := hl.trans (sub_le_sub (weight_ceil j hp) (ref_down j hp))
    rw [← sub_div] at hh
    refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (2.8:ℝ)^2)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) he.le)
    rw [Nat.cast_mul,cast_cut]
    refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (le_max_left _ 0) he.le) (by positivity : 0 ≤ (2.8:ℝ)^2)) ?_
    norm_num only [A,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by field_simp; ring)

theorem kernel_up {u : ℝ} (j : ℕ) (hj : 0 < j*10000/T) (hu : (j:ℝ)/A ≤ u) :
    kernel Sel.weight 2.8 u ≤ (weight j:ℝ)/Q := by
  have hq := qpos
  have h₁ : ((j*10000/T:ℕ):ℝ)/10000 ≤ u/2.8 := by
    have hd := down_le (j*10000) T
    norm_num [T] at hd ⊢
    norm_num [A] at hu
    linarith only [hd,hu]
  rw [kernel,weight]
  refine (div_le_div_of_nonneg_right ((weight_anti (by positivity) h₁).trans
    (baseWeight_up _ hj)) (by positivity : 0 ≤ (2.8:ℝ)^2)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) hq.le)
  rw [Nat.cast_mul]
  norm_num only [AA,T,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by field_simp; ring)

end
end Halfspace.Two.Sel.Middle
