import Half.TestFlatGain

/-! # Integrated central gain in the normalized first moment -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
open MeasureTheory (volume)
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {d a L : ℝ}

lemma scale_even_moment (hd : 0 < d) (j : ℕ) (u v : ℝ) :
    d^j * √d * (∫ t in u..v, t^(2*j) * bell (√d*t)) =
      ∫ x in √d*u..√d*v, x^(2*j) * bell x := by
  have hs := sqrt_pos.mpr hd
  have h := integral_comp_mul_left (a := u) (b := v) (fun x => x^(2*j) * bell x) hs.ne'
  simp only [mul_pow,pow_mul,sq_sqrt hd.le,smul_eq_mul,mul_assoc] at h
  rw [integral_const_mul] at h
  apply mul_left_cancel₀ (inv_ne_zero hs.ne')
  simp only [← pow_mul] at h
  rw [← h]
  field_simp

lemma flat_second_tail (hd : 0 < d) (ha : 0 < a) (hu : a ≤ π/2) :
    d * √d * (∫ t in a..π/2, t^2 * |cos t|^d) ≤ (√d*a+1/(√d*a))*bell (√d*a) := by
  have hc := cos_rpow_cont hd.le
  have hf : Continuous fun t : ℝ => t^2 * |cos t|^d := by fun_prop
  have hg : Continuous fun t : ℝ => t^2 * bell (√d*t) := by fun_prop
  have h := integral_mono_on (μ := volume) hu (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun t ht => mul_le_mul_of_nonneg_left
      (flat_gaussian hd.le (ha.le.trans ht.1) ht.2) (sq_nonneg _)
  have he := scale_even_moment hd 1 a (π/2)
  rw [pow_one,mul_one] at he
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d * √d)).trans
    (he.le.trans (bell_second_tail (by positivity) (by gcongr)))

def secondFactor (d a : ℝ) :=
  (1-0.251/d)*(1-1/d)*area - (√d*a+1/(√d*a))*bell (√d*a)

lemma flat_second_inner (hd : 162 ≤ mass k) (ha : 0 < a) (hu : a ≤ π/2) :
    secondFactor (mass k) a ≤
      mass k * √(mass k) * (∫ t in (0:ℝ)..a, t^2 * |cos t|^(mass k)) := by
  let d := mass k
  have hp : 0 < d := by unfold d; linarith
  have he := flat_second (show 3 < d by unfold d; linarith)
  have hc := cos_rpow_cont hp.le
  have hf : Continuous fun t : ℝ => t^2 * |cos t|^d := by fun_prop
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
    (hf.intervalIntegrable a (π/2))] at he
  have hw : (d-0.251)*area ≤ √d*(π/2)*(d*pm d) := by
    have h := mul_le_mul_of_nonneg_right (wallis_flat hd) area_pos.le
    have hs := congrArg (· * (d*pm d)) (scale_area hp)
    unfold d at *
    linarith only [h,hs]
  have ht := flat_second_tail hp ha hu
  unfold secondFactor
  change (1-0.251/d)*(1-1/d)*area - _ ≤ d*√d*_
  rw [sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
  have hh : d^2 * ((1-0.251/d)*(1-1/d)*area) = (d-1)*((d-0.251)*area) := by
    field_simp
  rw [hh]
  refine (mul_le_mul_of_nonneg_left hw (show 0 ≤ d-1 by unfold d; linarith)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ d*√d by positivity),
    mul_le_mul_of_nonneg_left ht (sq_nonneg d)]

lemma central_gain (hd : 162 ≤ mass k) (he : EvenForm k)
    (ha : 0 < a) (hu : a ≤ 1.57) (hb : ∀ i, a*|vec k i| ≤ 1.57)
    (hp : 0 ≤ L) (hl : L ≤ (∑ i, vec k i ^ 4) - mass k) :
    L/(12*mass k) * (secondFactor (mass k) a - 15*L/(24*mass k^2)*area) ≤
      √(mass k) * ∫ t in (0:ℝ)..a, gainIntegrand k t := by
  let d := mass k
  have hpos : 0 < d := by unfold d; linarith
  have hc := cos_rpow_cont hpos.le
  have hf : Continuous fun t : ℝ => L/12*(t^2 * |cos t|^d) := by fun_prop
  have hg : Continuous fun t : ℝ => L^2/288*(t^6 * bell (√d*t)) := by fun_prop
  have hi := (gain_inversion he (by linarith)).integrable.mono_set
    (show Set.uIcc 0 a ⊆ Set.uIcc 0 (π/2) by
      rw [Set.uIcc_of_le ha.le,Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc le_rfl (by linarith [pi_gt_d6]))
  have h := integral_mono_on_of_le_Ioo ha.le ((hf.sub hg).intervalIntegrable _ _) hi
    (fun t ht => point_gain ht.1 (ht.2.le.trans hu) (fun i =>
      (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)).trans (hb i)) hp hl)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    integral_const_mul,integral_const_mul] at h
  have hm := (moments (show 0 ≤ √d*a by positivity)).2.2
  unfold truncated at hm
  have hs := scale_even_moment hpos 3 0 a
  rw [mul_zero] at hs
  have h₆ := hs.le.trans hm
  have h₂ := flat_second_inner hd ha (by linarith [pi_gt_d6])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sqrt_nonneg d))
  change L/(12*d) * (secondFactor d a - 15*L/(24*d^2)*area) ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 288*d^3 by positivity)
  rw [show 288*d^3 * (L/(12*d) * (secondFactor d a - 15*L/(24*d^2)*area)) =
    24*L*d^2*secondFactor d a - L^2*(15*area) by field_simp; ring]
  norm_num at h₆
  unfold d at *
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 24*L*(mass k)^2 by positivity),
    mul_le_mul_of_nonneg_left h₆ (sq_nonneg L)]

end
end Halfspace.Two.Test
