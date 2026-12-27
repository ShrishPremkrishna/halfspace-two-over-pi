import Half.SelCorr

/-! # The lookup for the directional cosine correction -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma sqExp_mono (n : ℕ) : Monotone (sqExp false n) := by
  induction n with
  | zero => intro a b h; simpa only [sqExp] using h
  | succ n ih =>
    intro a b h
    rw [sqExp,sqExp]
    apply ih
    gcongr

lemma expo_pos {v : ℕ} (hv : v ≤ 2*E) : 0 < expo false v := by
  have he := epos
  have h₀ : ¬v ≥ 40*E := by unfold E at *; omega
  let x := ceilQ v 4096
  have h₁ : x ≤ E/2000 := by unfold x ceilQ E; unfold E at hv; omega
  have hx : x ≤ E := by omega
  have hh : 999*E/1000 ≤ (polyNat x-x^5)/(120*E^4) := by
    have ht : 20*x^3*E^2 ≤ 60*x^2*E^3 := by
      calc
        _ = 20*x^2*E^2*x := by ring
        _ ≤ 60*x^2*E^2*E := by gcongr; norm_num
        _ = _ := by ring
    have hh : x^5 ≤ 5*x^4*E := by
      rw [pow_succ]
      exact le_trans (Nat.mul_le_mul_left _ hx) (by gcongr; omega)
    have h₂ : (E-x)*(120*E^4) ≤ polyNat x-x^5 := by unfold polyNat; omega
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 120*E^4)).mpr
      ((Nat.mul_le_mul_right _ (show 999*E/1000 ≤ E-x by unfold E at *; omega)).trans h₂)
  simp only [expo,ite_eq_right h₀,Bool.false_eq_true,ite_false]
  exact lt_of_lt_of_le (by decide +kernel : 0 < sqExp false 12 (999*E/1000)) (sqExp_mono 12 hh)

def gDen (i : ℕ) := ceilQ (E*piH^2*i*i) (2*D^2*100000000)

lemma gDen_pos {i : ℕ} (hi : i < 5000) : 0 < expo false (gDen i) := by
  apply expo_pos
  have h₀ : gDen i ≤ gDen 5000 := by
    unfold gDen ceilQ
    gcongr
  exact h₀.trans (by decide)

lemma gDen_bound (i : ℕ) :
    (expo false (gDen i):ℝ)/E ≤ exp (-((π*((i:ℝ)/10000))^2/2)) := by
  have he := epos
  have hd := dpos
  refine (expo_lower _).trans (exp_le_exp.mpr (neg_le_neg ?_))
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right pi_bounds.2 (by positivity : 0 ≤ (i:ℝ)/10000)) 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) he.le)
  push_cast
  field_simp
  ring

lemma gUp_bound {i : ℕ} (hi : (i:ℝ)/10000 < 1/2) :
    exp (logFactor (i/10000)) ≤ (gUp i:ℝ)/Q := by
  have hi' : i < 5000 := by exact_mod_cast (show (i:ℝ) < 5000 by linarith)
  have hc := half_cos_pos (show |(i:ℝ)/10000| < 1/2 by rwa [abs_of_nonneg (by positivity)])
  have hq := qpos
  have hd := dpos
  have he := epos
  have hp : 0 < (expo false (gDen i):ℝ) := by exact_mod_cast gDen_pos hi'
  rw [gUp,ite_eq_right (not_le.mpr hi'),Nat.cast_min,← min_div_div_right hq.le,div_self hq.ne']
  apply le_min
  · rw [exp_le_one_iff]
    exact (logFactor_quartic (show |(i:ℝ)/10000| < 1/2 by
      rwa [abs_of_nonneg (by positivity)])).trans (by
        have hh := pow_nonneg (show 0 ≤ π*((i:ℝ)/10000) by positivity) 4
        linarith)
  rw [logFactor,exp_add,exp_log hc,← div_inv_eq_mul,← exp_neg]
  have hn := sine_up (5000-i) (by omega)
  rw [Nat.cast_sub hi'.le,Nat.cast_ofNat,
    show π*(5000-(i:ℝ))/10000 = π/2-π*(i/10000) by ring,sin_pi_div_two_sub] at hn
  refine (div_le_div₀ (by positivity) hn (by positivity : 0 < (expo false (gDen i):ℝ)/E)
    (gDen_bound i)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) hq.le)
  simp only [Nat.cast_mul]
  unfold gDen at *
  field_simp

lemma gUp_project {i : ℕ} {u : ℝ} (hu : |u| < 1/2) (hi : (i:ℝ)/10000 ≤ |u|) :
    exp (logFactor u) ≤ (gUp i:ℝ)/Q := by
  have he : logFactor |u| = logFactor u := by
    rw [logFactor,logFactor,← abs_of_pos pi_pos,← abs_mul,cos_abs,sq_abs,abs_of_pos pi_pos]
  rw [← he]
  exact (exp_le_exp.mpr (logFactor_anti (by positivity) hi hu)).trans (gUp_bound (hi.trans_lt hu))

end
end Halfspace.Two.Sel.Middle
