import Half.SelMomentsCode

/-! # The rounding inequalities for a single origin rectangle -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma y2_enclose {i N : ℕ} (hN : 0 < N) :
    (y2lo i N:ℝ)/E ≤ (π*((i:ℝ)/N))^2 ∧ (π*((i:ℝ)/N))^2 ≤ (y2hi i N:ℝ)/E := by
  have he := epos
  have hd := dpos
  have hp := pil_pos
  constructor
  · refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans (le_trans (le_of_eq ?_)
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right pi_bounds.1 (by positivity : 0 ≤ (i:ℝ)/N)) 2))
    push_cast
    field_simp
  · refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right pi_bounds.2
      (by positivity : 0 ≤ (i:ℝ)/N)) 2).trans
      (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) he.le))
    push_cast
    field_simp

lemma gauss_start {x : ℝ} {i : ℕ} (hx : (i:ℝ)/E ≤ (π*x)^2) :
    normal x ≤ (expo true (i/2):ℝ)/E := by
  refine le_trans (exp_le_exp.mpr ?_) (expo_upper _)
  have he := epos
  have h := div_le_div_of_nonneg_right (down_le i 2) he.le
  rw [Nat.cast_ofNat,div_right_comm (i:ℝ) 2] at h
  linarith only [hx,h]

lemma gauss_end {x : ℝ} {i : ℕ} (hx : (π*x)^2 ≤ (i:ℝ)/E) :
    (expo false (ceilQ i 2):ℝ)/E ≤ normal x := by
  refine (expo_lower _).trans (exp_le_exp.mpr ?_)
  have he := epos
  have h := div_le_div_of_nonneg_right (le_up i 2) he.le
  rw [Nat.cast_ofNat,div_right_comm (i:ℝ) 2] at h
  linarith only [hx,h]

lemma quartic_up {z : ℕ} {x : ℝ} (hz : (z:ℝ)/E ≤ (π*x)^2) (v d : ℕ) :
    exp (-(((π*x)^2)^2/12*((v:ℝ)/1000)^2+(d:ℝ)/E)) ≤
      (expo true ((z*z/E)*v*v/(12*A)+d):ℝ)/E := by
  have he := epos
  refine le_trans (exp_le_exp.mpr ?_) (expo_upper _)
  rw [neg_le_neg_iff,Nat.cast_add,add_div,add_le_add_iff_right]
  have h := emul_le hz hz
  rw [← pow_two] at h
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 12)) (sq_nonneg _)))
  unfold emul
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,A]
  ring

lemma gain_code (g p y B : ℕ) :
    ((2*g*(E-p)*A/(y*B*B):ℕ):ℝ)/E ≤
      2*((g:ℝ)/E)*max (1-(p:ℝ)/E) 0/((y/E:ℝ)*((B:ℝ)/1000)^2) := by
  have he := epos
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans_eq ?_
  rw [show 1-(p:ℝ)/E = (E-(p:ℝ))/E by field_simp,
    ← zero_div (E:ℝ)]
  rw [max_div_div_right he.le,← cast_cut]
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,A]
  by_cases h : y = 0
  · simp [h]
  by_cases hb : B = 0
  · simp [hb]
  field_simp; ring

lemma loss_code (c g p : ℕ) :
    ((c:ℝ)/E)*((g:ℝ)/E)*((p:ℝ)/E) ≤ (ceilQ (c*g*p) (E*E):ℝ)/E := by
  have he := epos
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) he.le)
  push_cast
  ring

/-- If the final subtraction saturates, nonnegativity of the kernel term
after adding one suffices. No upper bound on the rounded prices is needed. -/
lemma center_cut {val : ℝ} {gain loss : ℕ} (h : (gain:ℝ)/E-(loss:ℝ)/E ≤ val)
    (hv : -1 ≤ val) : ((gain+E-loss:ℕ):ℝ)/E-1 ≤ val := by
  have he := epos
  rw [cast_cut,← max_div_div_right he.le,zero_div,sub_le_iff_le_add,max_le_iff,Nat.cast_add,
    sub_div,add_div,div_self he.ne']
  constructor <;> linarith only [h,hv]

end
end Halfspace.Two.Sel.Middle
