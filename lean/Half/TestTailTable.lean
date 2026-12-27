import Half.TestTail

/-! # The three pairs of tail costs in §9 -/
namespace Halfspace.Two.Test
open Real
noncomputable section

private lemma square_exp {x : ℝ} (hx : 0 ≤ x) : 1+x+x^2/2 ≤ exp x := by
  have h := le_of_deriv_nonneg (b := x)
    (f := fun y => exp y - (1+y+y^2/2)) (f' := fun y => exp y - (1+y))
    (fun y => by
      convert (hasDerivAt_exp y).sub (((hasDerivAt_id' y).const_add 1).add
        (((hasDerivAt_id' y).pow 2).div_const 2)) using 1
      ring)
    (by norm_num) (fun y _ _ => by linarith only [add_one_le_exp y]) x hx le_rfl
  exact sub_nonneg.mp h

def tailRat (c a : ℝ) :=
  let t := c*a^2/256
  (a/c+(2+1/c)/(a*c))/(1+t+t^2/2)^128

lemma tail_rat {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : tail c a ≤ tailRat c a := by
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+c*a^2/256+(c*a^2/256)^2/2)
    (square_exp (by positivity)) 128
  rw [← exp_natCast_mul,show (128:ℕ)*(c*a^2/256) = c*a^2/2 by push_cast; ring] at hh
  rw [tail,neg_div,exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hh

lemma area_lower : 1.253 ≤ area := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity)]
  linarith only [pi_gt_d4]

private lemma table {c a b e : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (he : 0 ≤ e)
    (h : tailRat c a + tailRat 0.5076 b ≤ e * 1.253) :
    tail c a + tail 0.5076 b ≤ e * area :=
  (add_le_add (tail_rat hc ha) (tail_rat (by norm_num) hb)).trans
    (h.trans (mul_le_mul_of_nonneg_left area_lower he))

lemma small_tail : tail (1-2*0.073) 4.071 + tail 0.5076 6.551 ≤ 0.006*area := by
  apply table <;> norm_num [tailRat]

lemma medium_tail : tail (1-2*0.08001) 3.888 + tail 0.5076 6.257 ≤ 0.009*area := by
  apply table <;> norm_num [tailRat]

lemma large_tail : tail (1-2*0.10) 3.478 + tail 0.5076 5.597 ≤ 0.039*area := by
  apply table <;> norm_num [tailRat]

end
end Halfspace.Two.Test
