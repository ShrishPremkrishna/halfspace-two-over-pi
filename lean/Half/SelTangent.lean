import Half.SelGuard

/-! # Lower tangents for the projected log correction -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section

def slopeAt (x : ℝ) := π*tan (π*x) - π^2*x

lemma slopeAt_nonneg {x : ℝ} (hx : 0 ≤ x) (hu : x < 1/2) : 0 ≤ slopeAt x := by
  have hp := half_cos_pos (show |x| < 1/2 by rwa [abs_of_nonneg hx])
  have hh := tan_quartic (by positivity : 0 ≤ π*x) (by nlinarith [pi_pos])
  have h : π*x ≤ tan (π*x) := by
    rw [tan_eq_sin_div_cos,le_div_iff₀ hp]
    linarith only [hh,show 0 ≤ cos (π*x)*(π*x)^3 by positivity]
  unfold slopeAt
  linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]

lemma factor_tangent {x y : ℝ} (hx : |x| < 1/2) (hy : |y| < 1/2) :
    slopeAt x*(y-x)-logFactor x ≤ -logFactor y := by
  have h (z : ℝ) (hz : |z| < 1/2) : z ∈ Set.Ioo (-1/2:ℝ) (1/2) :=
    ⟨by linarith [(abs_lt.mp hz).1],(abs_lt.mp hz).2⟩
  unfold slopeAt
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · have hh := logFactor_concave.slope_le_of_hasDerivAt (h x hx) (h y hy) hxy (logFactor_deriv hx)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hxy)] at hh
    linarith only [hh]
  · rw [hxy,sub_self,mul_zero,zero_sub]
  · have hh := logFactor_concave.le_slope_of_hasDerivAt (h y hy) (h x hx) hxy (logFactor_deriv hx)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hxy)] at hh
    linarith only [hh]

lemma log_prefix {z p n k : ℕ} {x : ℝ} (hx : 0 ≤ x) (hu : x < 1)
    (hz : (z:ℝ)/E ≤ x) (hp : (p:ℝ)/E ≤ x^(k+1)) (he : k+n = 80) :
    (∑ i ∈ range k, x^(i+1)/((i:ℝ)+1)) + (logSum z n p:ℝ)/E ≤ -log (1-x) := by
  have ha := epos
  induction n generalizing k p with
  | zero =>
    rw [logSum,Nat.cast_zero,zero_div,add_zero]
    exact sum_le_hasSum _ (fun i _ => by positivity)
      (hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hx]))
  | succ n ih =>
    have h₁ := ih (p := p*z/E) (k := k+1) (by
      rw [pow_succ x (k+1)]
      exact emul_le hp hz) (by omega)
    rw [sum_range_succ] at h₁
    rw [logSum,show 81-n-1 = k+1 by omega,Nat.cast_add,add_div,← add_assoc]
    refine le_trans (add_le_add (add_le_add le_rfl ?_) le_rfl) h₁
    refine (div_le_div_of_nonneg_right (down_le _ _) ha.le).trans ?_
    rw [Nat.cast_add,Nat.cast_one,div_right_comm]
    exact div_le_div_of_nonneg_right hp (by positivity)

def logCode (i : ℕ) :=
  let z := (Q-gUp i)*E/Q
  logSum z 80 z*A/E

lemma log_code {i : ℕ} (hi : (i:ℝ)/10000 < 1/2) :
    (logCode i:ℝ)/A ≤ -logFactor (i/10000) := by
  let z := (Q-gUp i)*E/Q
  let x := 1-exp (logFactor (i/10000))
  have hc : |(i:ℝ)/10000| < 1/2 := by rwa [abs_of_nonneg (by positivity)]
  have hh := logFactor_quartic hc
  have hx : 0 ≤ x :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (hh.trans (by
      have h := pow_nonneg (show 0 ≤ π*((i:ℝ)/10000) by positivity) 4
      linarith only [h])))
  have hu : x < 1 := sub_lt_self _ (exp_pos _)
  have he := epos
  have hq := qpos
  have ha := apos
  have hz : (z:ℝ)/E ≤ x := by
    refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans ?_
    rw [Nat.cast_mul,mul_div_right_comm,mul_div_cancel_right₀ _ he.ne',cast_cut,
      ← max_div_div_right hq.le,zero_div,sub_div,div_self hq.ne']
    exact max_le (sub_le_sub le_rfl (gUp_bound hi)) hx
  have h := log_prefix (n := 80) (k := 0) hx hu hz (p := z) (by simpa using hz) rfl
  rw [sum_range_zero,zero_add,show 1-x = exp (logFactor (i/10000)) from sub_sub_cancel _ _,
    log_exp] at h
  refine (div_le_div_of_nonneg_right (down_le _ _) ha.le).trans ?_
  rw [Nat.cast_mul,mul_div_right_comm,mul_div_cancel_right₀ _ ha.ne']
  exact h

def LineOK (w : Line) : Prop :=
  ∀ y : ℝ, y < 1/2 → (w.k:ℝ)/A*y-w.c/A ≤ -logFactor (max y 0)

lemma line_ok {i k K : ℕ} (hi : (i:ℝ)/10000 < 1/2)
    (hl : (k:ℝ)/A ≤ slopeAt (i/10000)) (hu : slopeAt (i/10000) ≤ (K:ℝ)/A) :
    LineOK ⟨k,ceilQ (K*i) 10000-logCode i⟩ := by
  intro y hy
  have ha := apos
  have hx : |(i:ℝ)/10000| < 1/2 := by rwa [abs_of_nonneg (by positivity)]
  have hm : |max y 0| < 1/2 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_lt hy (by norm_num)
  have hh := factor_tangent hx hm
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left y 0) (by positivity : 0 ≤ (k:ℝ)/A)
  have h₂ := mul_le_mul_of_nonneg_right hl (le_max_right y 0)
  have h₃ := mul_le_mul_of_nonneg_right hu (show 0 ≤ (i:ℝ)/10000 by positivity)
  have h₄ : (K:ℝ)/A*((i:ℝ)/10000) ≤ (ceilQ (K*i) 10000:ℝ)/A := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) ha.le)
    push_cast
    ring
  dsimp only
  rw [cast_cut,← max_div_div_right ha.le,sub_div]
  refine le_trans (sub_le_sub le_rfl (le_max_left _ _)) ?_
  linarith only [hh,h₁,h₂,h₃,h₄,log_code hi]

end
end Halfspace.Two.Sel.Middle
