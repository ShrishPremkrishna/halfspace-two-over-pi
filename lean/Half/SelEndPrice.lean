import Half.SelPrice

/-! # A convex majorant near the far end of the band -/

namespace Halfspace.Two.Sel
open Real
noncomputable section

def endPoly (x : ℝ) := (4/3+6*(max x 0)^2)*max x 0

lemma endPoly_mono : Monotone endPoly := by
  intro x y h
  unfold endPoly
  gcongr

lemma endPoly_pair (a : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    endPoly (a+x)+endPoly (a-x) ≤ endPoly (a+y)+endPoly (a-y) := by
  rcases le_total a x with h|h
  · refine add_le_add (endPoly_mono (by linarith)) ?_
    simp only [endPoly, max_eq_right (show a-x ≤ 0 by linarith),
      max_eq_right (show a-y ≤ 0 by linarith), le_refl]
  · have he (t : ℝ) : (4/3+6*(a-t)^2)*(a-t) ≤ endPoly (a-t) := by
      unfold endPoly
      rcases le_total 0 (a-t) with hh|hh
      · rw [max_eq_left hh]
      rw [max_eq_right hh, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hh
    refine le_trans ?_ (add_le_add le_rfl (he y))
    simp only [endPoly, max_eq_left (show 0 ≤ a+x by linarith), max_eq_left (sub_nonneg.mpr h),
      max_eq_left (show 0 ≤ a+y by linarith)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy 2) (hx.trans h)]

lemma endPoly_sine {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/4) :
    4/3*(π*t)^2 ≤ (4/3+6*t^2)*sin (π*t)^2 := by
  have hp : π^2 ≤ 10 := by nlinarith [pi_lt_d2,pi_pos]
  have ht' : t^2 ≤ 1/16 := by nlinarith
  have hh : (π*t)^2 ≤ 10*t^2 := by rw [mul_pow]; gcongr
  have hs : 0 ≤ π*t-(π*t)^3/6 := by
    linarith [mul_le_mul_of_nonneg_left (show (π*t)^2 ≤ 6 by linarith) (mul_nonneg pi_pos.le ht)]
  have h : (π*t)^2*(1-10*t^2/3) ≤ sin (π*t)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ hs (sin_ge_sub_cube (by positivity)) 2)
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (π*t)), show 0 ≤ (π*t)^6 by positivity]
  have hn : 4/3 ≤ (4/3+6*t^2)*(1-10*t^2/3) := by
    linarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg t), sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (π*t)),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 4/3+6*t^2 by positivity)]

theorem weight_end {s : ℝ} (hs : 3/4 ≤ s) : weight s ≤ endPoly (1-s) := by
  rcases lt_or_ge s 1 with hl|hl
  · have h := show s ∈ Set.Ioo (0:ℝ) 1 from ⟨by linarith,hl⟩
    have ht := sub_pos.mpr hl
    have hp := (band_sin h).2
    have hh := endPoly_sine ht.le (by linarith)
    rw [mul_sub π, mul_one, sin_pi_sub] at hh
    rw [weight_band h, endPoly, max_eq_left ht.le, div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg ht.le pi_pos.le),
      sin_ge_sub_cube (show 0 ≤ 2*π*(1-s) by positivity)]
  · rw [weight, ite_eq_right (show ¬(0<s ∧ s<1) from fun h => hl.not_gt h.2),
      endPoly, max_eq_right (sub_nonpos.mpr hl), mul_zero]

def endPair (T u d : ℝ) :=
  (endPoly (1-(u-d)/T) + endPoly (1-(u+d)/T))/T^2

lemma end_pair_le {u d U D T : ℝ} (ht : 0 < T) (hu : U ≤ u)
    (hd : 0 ≤ d) (hD : d ≤ D) (he : 3/4 ≤ (U-D)/T) :
    kernel weight T (u-d)+kernel weight T (u+d) ≤ endPair T U D := by
  rw [kernel, kernel, ← add_div, endPair]
  apply div_le_div_of_nonneg_right _ (sq_nonneg T)
  have hl := div_le_div_of_nonneg_right (sub_le_sub hu hD) ht.le
  have hr := div_le_div_of_nonneg_right (show U-D ≤ u+d by linarith) ht.le
  refine (add_le_add (weight_end (he.trans hl)) (weight_end (he.trans hr))).trans ?_
  refine le_trans (add_le_add (endPoly_mono (show 1-(u-d)/T ≤ 1-(U-d)/T by gcongr))
    (endPoly_mono (show 1-(u+d)/T ≤ 1-(U+d)/T by gcongr))) ?_
  convert endPoly_pair (1-U/T) (div_nonneg hd ht.le) (div_le_div_of_nonneg_right hD ht.le)
    using 2 <;> ring_nf

end
end Halfspace.Two.Sel
