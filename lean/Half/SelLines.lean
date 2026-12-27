import Half.SelTangent

/-! # Rounding the tangent slope down and its intercept independently -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {i : ℕ}

def slopeLo (i : ℕ) :=
  A*piL*(sine i-10000)/(D*(sine (5000-i)+10000))-ceilQ (A*piH^2*i) (D^2*10000)
def slopeHi (i : ℕ) :=
  ceilQ (A*piH*(sine i+10000)) (D*(sine (5000-i)-10000))-A*piL^2*i/(D^2*10000)

lemma sin_arg (i : ℕ) : π*i/10000 = π*(i/10000:ℝ) := mul_div_assoc _ _ _
lemma cos_arg (hi : i < 5000) : sin (π*((5000-i:ℕ):ℝ)/10000) = cos (π*(i/10000:ℝ)) := by
  rw [Nat.cast_sub hi.le,Nat.cast_ofNat,show π*(5000-(i:ℝ))/10000 =
    π/2-π*(i/10000) by ring,sin_pi_div_two_sub]

lemma pi_term (u i : ℕ) :
    ((A*u^2*i:ℕ):ℝ)/((D^2*10000:ℕ):ℝ)/A = ((u:ℝ)/D)^2*((i:ℝ)/10000) := by
  have ha := apos
  have hd := dpos
  push_cast
  field_simp

lemma tan_term (u s c : ℕ) :
    ((A*u*s:ℕ):ℝ)/((D*c:ℕ):ℝ)/A = ((u:ℝ)/D)*(((s:ℝ)/D)/((c:ℝ)/D)) := by
  have ha := apos
  have hd := dpos
  push_cast
  by_cases h : c = 0
  · simp [h]
  field_simp

lemma slope_bracket (hi : i < 5000) :
    (slopeLo i:ℝ)/A ≤ slopeAt (i/10000) ∧ slopeAt (i/10000) ≤ (slopeHi i:ℝ)/A := by
  have ha := apos
  have hd := dpos
  have h₀ : (i:ℝ) < 5000 := by exact_mod_cast hi
  have h₁ : (i:ℝ)/10000 < 1/2 := by linarith
  have hs := sine_lo i (by omega)
  have hs' := sine_up i (by omega)
  have hc := sine_lo (5000-i) (by omega)
  have hc' := sine_up (5000-i) (by omega)
  have hp := sine_lo_pos (5000-i) (by omega) (by omega)
  rw [sin_arg] at hs hs'
  rw [cos_arg hi] at hc hc'
  have hh := hp.trans_le hc
  have hs₀ := (by positivity : 0 ≤ ((sine i-10000:ℕ):ℝ)/D).trans hs
  have pp := pil_pos
  have pq := pih_pos
  constructor
  · rw [slopeLo,cast_cut,← max_div_div_right ha.le,zero_div,sub_div]
    refine max_le ?_ (slopeAt_nonneg (by positivity) h₁)
    rw [slopeAt,tan_eq_sin_div_cos]
    apply sub_le_sub
    · refine (div_le_div_of_nonneg_right (down_le _ _) ha.le).trans ?_
      rw [tan_term]
      exact mul_le_mul pi_bounds.1 (div_le_div₀ hs₀ hs hh hc') (by positivity) pi_pos.le
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) ha.le)
      rw [pi_term]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pi_pos.le pi_bounds.2 2) (by positivity)
  · rw [slopeHi,cast_cut,← max_div_div_right ha.le,sub_div,slopeAt,tan_eq_sin_div_cos]
    apply le_max_of_le_left
    apply sub_le_sub
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) ha.le)
      rw [tan_term]
      exact mul_le_mul pi_bounds.2 (div_le_div₀ (by positivity) hs' hp hc)
        (div_nonneg hs₀ hh.le) (by positivity)
    · refine (div_le_div_of_nonneg_right (down_le _ _) ha.le).trans ?_
      rw [pi_term]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pi_bounds.1 2)
        (by positivity)

lemma tangent_ok (hi : i < 5000) : LineOK (tangent i) := by
  have h : (i:ℝ) < 5000 := by exact_mod_cast hi
  exact line_ok (by linarith : (i:ℝ)/10000 < 1/2) (slope_bracket hi).1 (slope_bracket hi).2

theorem lines_ok (w : Line) (hw : w ∈ lines) : LineOK w := by
  rw [lines,List.mem_cons,List.mem_map] at hw
  rcases hw with rfl|⟨i,hi,rfl⟩
  · intro y hy
    have h : |max y 0| < 1/2 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_lt hy (by norm_num)
    simp only [Nat.cast_zero,zero_div,zero_mul,sub_zero,neg_nonneg]
    exact (logFactor_quartic h).trans
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
  apply tangent_ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

end
end Halfspace.Two.Sel.Middle
