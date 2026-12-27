import Half.TestOuterDrift
import Half.TestFitInt

/-! # Combining the unshifted terms before bounding outer arcs -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
open MeasureTheory (volume)
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {a b c r t K : ℝ}

lemma central_mass (hd : 0 < mass k) (ha : 0 < a)
    (hb : ∀ i, a * |vec k i| ≤ 1.57) (hk : 0 ≤ K)
    (hf : ∑ i, vec k i ^ 4 ≤ K * mass k ^ 2) :
    (1-K/2)*area - bell (√(mass k)*a)/(√(mass k)*a) ≤
      √(mass k) * ∫ t in (0:ℝ)..a, phi (t • vec k) := by
  have hs := sqrt_pos.mpr hd
  have he (t : ℝ) : (√(mass k)*t) • unitBlock k = t • vec k := by
    change _ • ((√(mass k))⁻¹ • vec k) = _
    rw [smul_smul,mul_comm _ t,mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
  have h := integral_comp_mul_left (a := 0) (b := a)
    (fun x : ℝ => phi (x • unitBlock k)) hs.ne'
  simp only [he,mul_zero,smul_eq_mul] at h
  rw [h,mul_inv_cancel_left₀ hs.ne']
  apply inner_mass_bound (by positivity) hk (unit_self hd)
  · have hu (i : Fin n) : unitBlock k i ^ 4 = vec k i ^ 4 / mass k ^ 2 := by
      rw [← Even.pow_abs (by decide : Even (4:ℕ)),unit_abs,div_pow,
        Even.pow_abs (by decide : Even (4:ℕ)),show √(mass k)^4 = mass k^2 by
          rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hd.le]]
    simp only [hu,← sum_div]
    exact (div_le_iff₀ (by positivity)).mpr hf
  intro i
  rw [unit_abs,mul_comm _ a,mul_assoc,mul_div_cancel₀ _ hs.ne']
  exact hb i

lemma combined_integrable (hd : 1 < mass k) (he : EvenForm k) (r : ℝ) :
    IntervalIntegrable (combined k r) volume 0 (π/2) :=
  (gain_inversion he hd).integrable.add ((continuous_phi (vec k)).intervalIntegrable _ _ |>.const_mul r)

lemma combined_loss (k : Fin n → ℤ) (ht : 0 < t) (hu : t ≤ π/2)
    (hr : 0 ≤ r) (hr' : r ≤ 2) :
    -(|phi (t • vec k)| / sin t^2) ≤ combined k r t := by
  have hs := sin_pos_of_pos_of_lt_pi ht (by linarith)
  have h₁ : 0 ≤ r*sin t^2 := by positivity
  have h₂ : r*sin t^2 ≤ 2 := by
    exact (mul_le_of_le_one_right hr
      (by simpa using pow_le_pow_left₀ hs.le (sin_le_one t) 2)).trans hr'
  have hx := abs_le.mp (show |1-r*sin t^2| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  have hm : (1-r*sin t^2)*phi (t • vec k) ≤ |phi (t • vec k)| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hx)
  unfold combined gainIntegrand
  field_simp
  linarith only [hm,show 0 ≤ |cos t|^(mass k) by positivity]

lemma mass_loss_arc (hd : 1 < mass k) (he : EvenForm k)
    (ha : 0 < a) (hb : a ≤ b) (hu : b ≤ π/2) (hr : 0 ≤ r) (hr' : r ≤ 2)
    {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t ∈ Set.Icc a b, |phi (t • vec k)| ≤ f t) :
    -((∫ t in a..b, f t)/sin a^2) ≤ ∫ t in a..b, combined k r t := by
  have hi := sub_arc (combined_integrable hd he r) ha.le hb hu
  rw [← integral_div,← integral_neg]
  apply integral_mono_on hb (((hf.intervalIntegrable _ _).div_const _).neg) hi
  intro t ht
  refine le_trans ?_ (combined_loss k (ha.trans_le ht.1) (ht.2.trans hu) hr hr')
  have hs := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hl : sin a ≤ sin t := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith) (ht.2.trans hu) ht.1
  exact neg_le_neg ((div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (pow_le_pow_left₀ hs.le hl 2)).trans (div_le_div_of_nonneg_right (h t ht) (sq_nonneg _)))

lemma mass_loss_tail (hd : 1 < mass k) (he : EvenForm k)
    (ha : 0 < a) (hb : a ≤ b) (hu : b ≤ π/2) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hc : 0 < c) (h : ∀ t ∈ Set.Icc a b, |phi (t • vec k)| ≤ bell (t*c)) :
    -(bell (a*c)/(a*c*c)/sin a^2) ≤ ∫ t in a..b, combined k r t := by
  exact le_trans (neg_le_neg (div_le_div_of_nonneg_right (bell_scaled ha hb hc) (sq_nonneg _)))
    (mass_loss_arc hd he ha hb hu hr hr' (f := fun t => bell (t*c)) (by fun_prop) h)

end
end Halfspace.Two.Test
