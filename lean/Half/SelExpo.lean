import Half.SelExpoStart

/-! # Enclosures after twelve squarings and the cutoff at forty -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma exp_large : exp (-(40:ℝ)) ≤ 50000/(E:ℝ) := by
  have h : (2.718:ℝ)^40 ≤ exp 40 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 40
    rw [← exp_natCast_mul] at hh
    rw [Nat.cast_ofNat,mul_one] at hh
    exact hh
  rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) epos]
  norm_num [E]
  linarith only [h]

lemma expo_hi_aux {v x a : ℕ} (hx : (x:ℝ) ≤ (v:ℝ)/4096)
    (ha : exp (-((x:ℝ)/E)) ≤ (a:ℝ)/E) :
    exp (-((v:ℝ)/E)) ≤ (sqExp true 12 a:ℝ)/E := by
  have he := epos
  refine le_trans ?_ ((pow_le_pow_left₀ (exp_pos _).le ha (2^12)).trans (square_upper 12 a))
  rw [← exp_natCast_mul,exp_le_exp]
  push_cast
  field_simp
  linarith only [hx]

lemma expo_lo_aux {v x a : ℕ} (hx : (v:ℝ)/4096 ≤ (x:ℝ))
    (ha : (a:ℝ)/E ≤ exp (-((x:ℝ)/E))) :
    (sqExp false 12 a:ℝ)/E ≤ exp (-((v:ℝ)/E)) := by
  have he := epos
  refine ((square_lower 12 a).trans (pow_le_pow_left₀ (by positivity) ha (2^12))).trans ?_
  rw [← exp_natCast_mul,exp_le_exp]
  push_cast
  field_simp
  linarith only [hx]

lemma expo_upper (v : ℕ) : exp (-((v:ℝ)/E)) ≤ (expo true v:ℝ)/E := by
  by_cases hv : v ≥ 40*E
  · have hh : (40:ℝ) ≤ (v:ℝ)/E := (le_div_iff₀ epos).mpr (by exact_mod_cast hv)
    simp only [expo,ite_eq_left hv,ite_true,Nat.cast_ofNat]
    exact (exp_le_exp.mpr (neg_le_neg hh)).trans exp_large
  · have hx : v/4096 ≤ E := by omega
    have h : ((v/4096:ℕ):ℝ) ≤ (v:ℝ)/4096 := by simpa using down_le v 4096
    simp only [expo,ite_eq_right hv,ite_true]
    exact expo_hi_aux h (start_upper hx)

lemma expo_lower (v : ℕ) : (expo false v:ℝ)/E ≤ exp (-((v:ℝ)/E)) := by
  by_cases hv : v ≥ 40*E
  · simp only [expo,ite_eq_left hv,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_div]
    exact (exp_pos _).le
  · have hx : ceilQ v 4096 ≤ E := by unfold ceilQ; omega
    have h : (v:ℝ)/4096 ≤ (ceilQ v 4096:ℝ) := by simpa using le_up v 4096
    simp only [expo,ite_eq_right hv,Bool.false_eq_true,ite_false]
    exact expo_lo_aux h (start_lower hx)

end
end Halfspace.Two.Sel.Middle
