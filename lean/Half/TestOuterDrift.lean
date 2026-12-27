import Half.TestDistance
import Half.TestCentralDrift

/-! # Bounding the cotangent integral away from the central expansion -/
namespace Halfspace.Two.Test
open Real intervalIntegral
open MeasureTheory (volume)
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {a b c t x y : ℝ}

lemma bell_anti (hx : 0 ≤ x) (hy : x ≤ y) : bell y ≤ bell x :=
  exp_le_exp.mpr (by linarith only [pow_le_pow_left₀ hx hy 2])

lemma bell_weight_anti (hx : 1 ≤ x) (hy : x ≤ y) : y*bell y ≤ x*bell x := by
  have hp : 0 < x := by linarith
  have h : y ≤ x*exp ((y^2-x^2)/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le)
    have hn : 2 ≤ x*(x+y) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hy)]
  refine (mul_le_mul_of_nonneg_right h (bell_pos _).le).trans_eq ?_
  rw [mul_assoc,bell,bell,← exp_add]
  congr 2
  ring

lemma drift_major (hv : dot v v = 1) (hx : 1 ≤ x)
    (h : x^2 ≤ distanceSq (t • vec k)) :
    |driftProduct k v t| ≤ 3.44*(x*bell x) := by
  let D := distanceSq (t • vec k)
  have hn : 0 ≤ D := dot_self_nonneg _
  have he := bell_weight_anti hx ((le_sqrt (by linarith) hn).mpr h)
  rw [bell,sq_sqrt hn] at he
  refine (drift_distance hv k t).trans ?_
  rw [mul_assoc,mul_comm (exp (-(distanceSq _)/2))]
  exact mul_le_mul exp_delete he (by positivity) (by norm_num)

lemma sub_arc {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (π/2))
    (ha : 0 ≤ a) (hb : a ≤ b) (hu : b ≤ π/2) : IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [Set.uIcc_of_le hb,Set.uIcc_of_le (by positivity)]
  exact Set.Icc_subset_Icc ha hu

lemma cot_bound (ht : 0 < t) (hu : t ≤ π/2) :
    |driftIntegrand k v t| ≤ |driftProduct k v t|/t := by
  have hs := sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hu
  have he : t*cos t ≤ sin t := by
    linarith only [tan_quartic ht.le hu,mul_nonneg hc (pow_nonneg ht.le 3)]
  rw [driftIntegrand,abs_div,abs_mul,abs_of_nonneg hc,abs_of_pos hs,div_le_div_iff₀ hs ht]
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (driftProduct k v t))]

lemma drift_tail (he : EvenForm k) (hv : dot v v = 1)
    (ha : 0 < a) (hb : a ≤ b) (hu : b ≤ π/2) (hc : 0 < c) (hl : 1 ≤ a*c)
    (h : ∀ t ∈ Set.Icc a b, (t*c)^2 ≤ distanceSq (t • vec k)) :
    |∫ t in a..b, driftIntegrand k v t| ≤ 3.44 * (bell (a*c)/(a*c)) := by
  have hi := sub_arc (drift_inversion he v).integrable ha.le hb hu
  have hg : Continuous fun t => 3.44*c*bell (t*c) := by fun_prop
  refine (abs_integral_le_integral_abs hb).trans ((integral_mono_on hb hi.abs
    (hg.intervalIntegrable _ _) ?_).trans ?_)
  · intro t ht
    have hp := ha.trans_le ht.1
    have hx := hl.trans (mul_le_mul_of_nonneg_right ht.1 hc.le)
    refine (cot_bound hp (ht.2.trans hu)).trans ((div_le_div_of_nonneg_right
      (drift_major hv hx (h t ht)) hp.le).trans_eq ?_)
    field_simp
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (bell_scaled ha hb hc)
    (show 0 ≤ 3.44*c by positivity)).trans_eq ?_
  field_simp

end
end Halfspace.Two.Test
