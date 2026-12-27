import Half.TestHighTiles

/-! # One shifted Gaussian envelope for all three errors -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {u x z t s q : ℝ}

lemma sine_delete (t : ℝ) : |sin t| *exp (dpi t^2/2) ≤ 2.56*dpi t := by
  rcases le_total (dpi t) 1.35 with h|h
  · have he : exp (dpi t^2/2) ≤ 2.56 := by
      refine (exp_le_exp.mpr (show dpi t^2/2 ≤ 1-0.088 by
        linarith only [pow_le_pow_left₀ (dpi_nonneg _) h 2])).trans ?_
      rw [exp_sub,div_le_iff₀ (exp_pos _)]
      linarith only [exp_one_lt_d9,add_one_le_exp 0.088]
    rw [mul_comm]
    exact mul_le_mul he (sin_distance _) (abs_nonneg _) (by norm_num)
  have he := exp_le_exp.mpr (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (dpi_nonneg t) (dpi_le t) 2) (by norm_num : (0:ℝ) ≤ 2))
  refine (mul_le_of_le_one_left (exp_pos _).le (abs_sin_le_one _)).trans ?_
  linarith only [h,he,exp_delete]

lemma drift_sharp (hv : dot v v = 1) (ht : 1 ≤ u)
    (hd : u^2 ≤ distanceSq (t • vec k)) :
    |driftProduct k v t| ≤ 2.56 * (u*bell u) := by
  have hn : 0 ≤ distanceSq (t • vec k) := dot_self_nonneg _
  have he := bell_weight_anti ht ((le_sqrt (by linarith) hn).mpr hd)
  rw [bell,sq_sqrt hn] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2.56))
  rw [mul_comm (√_),← mul_assoc,drift_sum,distance_eq]
  refine cs_major (w := fun i => dpi ((t • vec k) i)) hv (by positivity) ?_
  intro i
  rw [abs_mul,abs_of_nonneg (dpi_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (single_bound (b := t • vec k)
    (r := fun i => dpi ((t • vec k) i)^2) i (fun j => abs_cos_le _)) (abs_nonneg _)).trans ?_
  rw [sub_div,sub_eq_add_neg,exp_add,← mul_assoc,mul_right_comm (2.56:ℝ),neg_div]
  exact mul_le_mul_of_nonneg_right (sine_delete _) (exp_pos _).le

lemma exp_price {D B : ℤ} (hd : 0 ≤ D) (hb : upperExp D ≤ B)
    (hu : u ≤ -(pico D)/2) (he : pico B ≤ q) : exp u ≤ q :=
  (exp_le_exp.mpr hu).trans ((upperExp_valid hd).trans
    ((show pico (upperExp D) ≤ pico B from div_le_div_of_nonneg_right
      (by exact_mod_cast hb) (by norm_num)).trans he))

lemma envelope_ratio (hx : 1 ≤ x) (hu : x ≤ u) (hz : 1.1 ≤ z) (hz' : z ≤ u)
    (he : exp (0.605-1.1*x) ≤ q) :
    bell u ≤ q*bell (u-z) ∧ u*bell u ≤ x*q*bell (u-z) := by
  have hp : 0 < x := by linarith
  have hs : u ≤ x*exp (1.1*(u-x)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le)
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx),hu]
  have hh : exp (1.1*(u-x))*bell u = exp (0.605-1.1*x)*bell (u-1.1) := by
    unfold bell
    rw [← exp_add,← exp_add]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_right hs (bell_pos u).le
  rw [mul_assoc,hh,← mul_assoc] at hm
  have ha : u*bell u ≤ x*q*bell (u-z) := hm.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left he hp.le)
      (bell_anti (by linarith) (by linarith)) (bell_pos _).le
      (mul_nonneg hp.le ((exp_pos _).le.trans he)))
  exact ⟨le_of_mul_le_mul_left (by
    linarith only [ha,mul_le_mul_of_nonneg_right hu (bell_pos u).le]) hp,ha⟩

lemma outer_constants (ht : 0.4 ≤ t) (hπ : t ≤ π/2) (hu : 3.63 ≤ u)
    (hh : 5.08 ≤ u ∨ 0.94 ≤ t) (hz : 1.1 ≤ z) (hz' : z ≤ 1.3) :
    bell u ≤ 0.054*bell (u-z)*sin t^2 ∧
    2.56*(u*bell u)*cos t ≤ 0.26*bell (u-z)*sin t := by
  have aux (a x q : ℝ) (ha : 0 ≤ a) (ha' : a ≤ t) (hx : 1 ≤ x) (hx' : x ≤ u)
      (he : exp (0.605-1.1*x) ≤ q) (hs : 0 ≤ a-a^3/6)
      (hm : q ≤ 0.054*(a-a^3/6)^2) (hd : 2.56*(x*q) ≤ 0.26*(a+a^3/3)) :
      bell u ≤ 0.054*bell (u-z)*sin t^2 ∧
      2.56*(u*bell u)*cos t ≤ 0.26*bell (u-z)*sin t := by
    obtain ⟨hb,hw⟩ := envelope_ratio hx hx' hz (by linarith) he
    have hl := (sin_ge_sub_cube ha).trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith) hπ ha')
    have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hπ
    have hp := (bell_pos (u-z)).le
    have hf : cos t*(a+a^3/3) ≤ sin t := (mul_le_mul_of_nonneg_left
      (by linarith only [ha',pow_le_pow_left₀ ha ha' 3] : a+a^3/3 ≤ t+t^3/3)
      hc).trans (tan_quartic (by linarith) hπ)
    constructor
    · linarith only [hb,mul_le_mul_of_nonneg_right hm hp,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hl 2) hp]
    linarith only [mul_le_mul_of_nonneg_right hw hc,
      mul_le_mul_of_nonneg_right hd (mul_nonneg hp hc),mul_le_mul_of_nonneg_left hf hp]
  rcases hh with hh|hh
  · apply aux 0.4 5.08 0.00686 (by norm_num) ht (by norm_num) hh
    case he =>
      apply exp_price (D := 9966000000000) (B := 6860000000) (by decide) (by decide +kernel)
      all_goals norm_num [pico]
    all_goals norm_num
  apply aux 0.94 3.63 0.0338 (by norm_num) hh (by norm_num) hu
  case he =>
      apply exp_price (D := 6776000000000) (B := 33800000000) (by decide) (by decide +kernel)
      all_goals norm_num [pico]
  all_goals norm_num

lemma outside_gain (k : Fin n → ℤ) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hz : 1.1 ≤ z) (hz' : z ≤ 1.3) : Outside k z 0.054 (fun t => -combined k s t) := by
  intro t ht u hu hh hd
  have hp : 0 < t := by linarith only [ht.1]
  have hn := sin_pos_of_pos_of_lt_pi hp (by linarith only [ht.2,hp])
  have he : |phi (t • vec k)| ≤ bell u :=
    (distance_bound _).trans (exp_le_exp.mpr (by linarith only [hd]))
  have hm := (outer_constants ht.1 ht.2 hu hh hz hz').1
  linarith only [combined_loss k hp ht.2 hs hs',
    (div_le_iff₀ (show 0 < sin t^2 by positivity)).mpr (he.trans hm)]

lemma outside_drift (k : Fin n → ℤ) (hv : dot v v = 1)
    (hz : 1.1 ≤ z) (hz' : z ≤ 1.3) : Outside k z 0.26 (fun t => -driftIntegrand k v t) := by
  intro t ht u hu hh hd
  have hp : 0 < t := by linarith only [ht.1]
  have hn := sin_pos_of_pos_of_lt_pi hp (by linarith only [ht.2,hp])
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [hp,ht.2]) ht.2
  refine (neg_le_abs _).trans ?_
  rw [driftIntegrand,abs_div,abs_mul,abs_of_nonneg hc,abs_of_pos hn,div_le_iff₀ hn]
  exact (mul_le_mul_of_nonneg_right (drift_sharp hv (by linarith) hd) hc).trans
    (outer_constants ht.1 ht.2 hu hh hz hz').2

end
end Halfspace.Two.Test
