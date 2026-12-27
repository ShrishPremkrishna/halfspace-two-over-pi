import Half.FlatTools

/-! # A phase bound from the inverse moment -/

namespace Halfspace.Y
open Real Finset

lemma one_sub_cos_le (x : ℝ) : |1 - cos x| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonneg (one_sub_cos_nonneg x)]; linarith [one_sub_sq_div_two_le_cos (x := x)]

private lemma cos_six {t : ℝ} (ht : 0 ≤ t) :
    1 - cos t ≤ t^2/2 - t^4/24 + t^6/720 := by
  have h₃ (x : ℝ) (hx : 0 ≤ x) (_ : x ≤ t) : 0 ≤ sin x - x + x^3/6 := by
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    linarith [sin_gt_sub_cube h]
  have h₄ := le_of_deriv_nonneg (f := fun x => 1 - cos x - x^2/2 + x^4/24)
    (fun x => by
      refine ((((hasDerivAt_cos x).const_sub 1).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv ?_
      norm_num; ring) (by norm_num) h₃
  have h₅ := le_of_deriv_nonneg (f := fun x => x - sin x - x^3/6 + x^5/120)
    (fun x => by
      refine ((((hasDerivAt_id x).sub (hasDerivAt_sin x)).sub
        ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).congr_deriv ?_
      norm_num; ring) (by norm_num) h₄
  have h₆ := le_of_deriv_nonneg (f := fun x => x^2/2 + cos x - 1 - x^4/24 + x^6/720)
    (fun x => by
      refine ((((((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_cos x)).sub_const 1).sub
        ((hasDerivAt_pow 4 x).div_const 24)).add ((hasDerivAt_pow 6 x).div_const 720)).congr_deriv ?_
      norm_num; ring) (by norm_num) h₅ t ht le_rfl
  linarith

private lemma pi2 : π^2 ≤ 9.87 := by nlinarith [pi_lt_d4, pi_pos]

private lemma phase_near {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.4) :
    1 - cos (2*π*y) ≤ 21.8 * (1-y) * y^2 := by
  have hl : 9.869 ≤ π^2 := by nlinarith [pi_gt_d4]
  have hu : 2*π^4/45 ≤ 4.34 := by nlinarith [pi2, sq_nonneg π]
  have hp : 3.289 - 4.34*y^2 ≤ π^2/3 - 2*π^4/45*y^2 := by
    linarith only [hl, mul_le_mul_of_nonneg_right hu (sq_nonneg y)]
  have aux (a : ℝ) (ha : a ≤ 3.289 - 4.34*y^2) (hb : 0 ≤ 1-a*y^2)
      (hc : 19.74*(1-a*y^2) ≤ 21.8*(1-y)) : 1 - cos (2*π*y) ≤ 21.8*(1-y)*y^2 := by
    refine (cos_six (show 0 ≤ 2*π*y by positivity)).trans ?_
    calc
      _ = 2*π^2*(1-(π^2/3-2*π^4/45*y^2)*y^2)*y^2 := by ring
      _ ≤ 2*π^2*(1-a*y^2)*y^2 := by gcongr; exact ha.trans hp
      _ ≤ 19.74*(1-a*y^2)*y^2 := by gcongr; linarith [pi2]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  rcases le_or_gt y 0.25 with h | h
  · apply aux 3 <;> nlinarith [sq_nonneg (59.22*y-10.9)]
  rcases le_or_gt y 0.30 with h' | h'
  · apply aux 2.89 <;> nlinarith [sq_nonneg (y-0.25)]
  apply aux 2.58 <;> nlinarith [sq_nonneg (y-0.30)]

private lemma phase_zero (y : ℝ) : 1 - cos (2*π*y) ≤ 19.74*y^2 := by
  refine ((le_abs_self _).trans (one_sub_cos_le _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right pi2 (sq_nonneg y)]

theorem phase_point {z : ℝ} (hz : 0 ≤ z) :
    1 - cos (2*π*z) ≤ 21.8*z*(z-1)^2 := by
  rcases le_or_gt z 0.35 with h | h
  · refine (phase_zero z).trans ?_
    have hh : 19.74*z ≤ 21.8*(z-1)^2 := by nlinarith [sq_nonneg (z-0.35)]
    linarith only [mul_le_mul_of_nonneg_left hh hz]
  rcases le_or_gt z 0.6 with h' | h'
  · have hh : 0 ≤ 1.4*z-z^2-0.16 := by nlinarith
    linarith only [neg_one_le_cos (2*π*z), mul_nonneg (sub_nonneg.mpr h') hh]
  rw [← cos_sub_two_pi, show 2*π*z-2*π = 2*π*(z-1) by ring]
  rcases le_or_gt 1 z with h1 | h1
  · exact (phase_zero _).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  rw [show 2*π*(z-1) = -(2*π*(1-z)) by ring, cos_neg]
  linarith only [phase_near (y := 1-z) (by linarith) (by linarith)]

variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

theorem phase_mean {e : ℝ} (hn : 4 ≤ n)
    (h : E (fun x y => let z := |form a b x y| / scale n (dot a a)
                       z*(z-1)^2) ≤ e) :
    1 - 21.8*e ≤ E (fun x y => cos (2*π / scale n (dot a a) * form a b x y)) := by
  let d := scale n (dot a a)
  have hd : 0 < d := scale_pos hn (dot_self_nonneg _)
  have aux (t : ℝ) : 1 - cos (2*π/d*t) ≤ 21.8*(|t|/d*(|t|/d-1)^2) := by
    have hh := phase_point (z := |t|/d) (by positivity)
    rw [← cos_abs (2*π/d*t), abs_mul, abs_of_pos (show 0 < 2*π/d by positivity),
        show 2*π/d*|t| = 2*π*(|t|/d) by ring, ← mul_assoc]
    exact hh
  have hh := E_mono (fun x y => aux (form a b x y))
  rw [E_sub, E_const, E_mul_left] at hh
  exact sub_le_comm.mp (hh.trans (mul_le_mul_of_nonneg_left h (by norm_num)))

end Halfspace.Y
