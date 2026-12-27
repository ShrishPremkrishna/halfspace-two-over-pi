import Half.TestMidCut

/-! # Uniform first moment and mass in the intermediate range -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b R d a : ℝ}

lemma mid_sin_cost (hd : 0 < d) (ha : 0 < a) (hu : a ≤ 0.53)
    (hy : 4.86 ≤ a*cutRate d) (hx : √d ≤ 1.25*(a*cutRate d)^2) :
    √d*(bell (a*cutRate d)/(a*cutRate d*cutRate d)/sin a^2) ≤ 0.0001 := by
  let y := a*cutRate d
  have hp : 0 < y := by unfold y cutRate; positivity
  have hs : 0.90*a ≤ sin a := by
    have hh : a^3 ≤ a*0.53^2 := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu 2) ha.le]
    linarith only [sin_ge_sub_cube ha.le,hh,ha]
  have h₁ : 0.9 ≤ y*sin a := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hd)
    change √d ≤ 1.25*y^2 at hx
    unfold y cutRate at *
    linarith only [hx,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sqrt_nonneg d))
      hp.le,mul_nonneg ha.le (mul_nonneg hp.le (sqrt_nonneg d))]
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  rw [mul_pow] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (bell_pos y).le
  have h₄ := mul_le_mul_of_nonneg_right (tail486 hy).1 (show 0 ≤ y*sin a^2 by positivity)
  change y*bell y*(y*sin a^2) ≤ _ at h₄
  change √d*(bell y/(y*(0.774*√d))/sin a^2) ≤ _
  have hsin : 0 < sin a := by linarith only [ha,hs]
  field_simp
  linarith only [h₃,h₄,mul_nonneg hp.le (sq_nonneg (sin a))]

namespace MidData
variable (h : MidData k b R)
include h

lemma first_phi (t : ℝ) (ht : t ∈ Set.Icc (cutAngle b) (π/4)) :
    |phi (t • vec k)| ≤ bell (t*cutRate (mass k)) :=
  (distance_bound _).trans (exp_le_exp.mpr (by linarith only [h.first_distance t ht]))

lemma mass_mid :
    1-0.5*R/mass k-0.00002 ≤ normFactor k*prob k := by
  let a := cutAngle b
  let c := cutRate (mass k)
  have hp := h.pos
  have hc : 0 < c := by unfold c cutRate; positivity
  have ha := h.angle.1
  have hu := h.angle.2.2
  have he := central_mass hp ha h.unit_cut
    (show 0 ≤ R/mass k from div_nonneg (by linarith only [h.lo]) hp.le)
    (by rw [h.fourth,sq,← mul_assoc,div_mul_cancel₀ _ hp.ne'])
  have hf := continuous_phi (vec k)
  have hm : -(bell (a*c)/(a*c*c)) ≤ ∫ t in a..π/4, phi (t • vec k) := by
    rw [neg_le,← integral_neg]
    exact (integral_mono_on hu ((hf.intervalIntegrable _ _).neg)
      ((by fun_prop : Continuous fun t => bell (t*c)).intervalIntegrable _ _)
      (fun t ht => (neg_le_abs _).trans (h.first_phi t ht))).trans (bell_scaled ha hu hc)
  have ht : √(mass k)*(bell (a*c)/(a*c*c)) ≤ 0.000003 := by
    rw [← div_div,show c = 0.774*√(mass k) from rfl]
    have hh := (tail486 h.cutoff.1).2
    unfold cutRate at hh
    rw [show ∀ x : ℝ, √(mass k)*(x/(0.774*√(mass k))) = x/0.774 from fun x => by field_simp]
    change bell (a*(0.774*√(mass k)))/(a*(0.774*√(mass k))) ≤ _ at hh
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hh]
  have hb := bracket_area hp (fun t => phi (t • vec k))
  rw [(probability_inversion hp h.even).normalize,← integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (π/4)) (hf.intervalIntegrable (π/4) _),
    ← integral_add_adjacent_intervals (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a _)] at hb
  apply le_of_mul_le_mul_right _ area_pos
  have hl := low_bell_tail h.inner_cut
  change bell (√(mass k)*a)/(√(mass k)*a) ≤ _ at hl
  change _ - bell (√(mass k)*a)/(√(mass k)*a) ≤
    √(mass k)*(∫ t in (0:ℝ)..a, phi (t • vec k)) at he
  rw [mul_div_assoc]
  linarith only [hb,he,ht,hl,h.end_phi,mul_le_mul_of_nonneg_left hm (sqrt_nonneg (mass k)),one_area]

lemma mean_mid :
    mass k-0.251+0.0814*(R-1)-0.0002 ≤ normFactor k * F (vec k) := by
  have hd : 1 < mass k := by linarith only [h.large]
  have hp := h.pos
  have ha := h.angle.1
  have hu := h.angle.2.2
  have hn : 0 ≤ R-1 := by linarith only [h.lo]
  have hg := central_gain h.large h.even ha (by linarith only [h.angle.2.1]) h.unit_cut
    (mul_nonneg hn hp.le) (by rw [h.fourth]; linarith)
  have hh := mid_factor h.large h.inner_cut h.hi
  have hm := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (R-1)*mass k/(12*mass k) by positivity)
  rw [show (R-1)*mass k/(12*mass k) = (R-1)/12 by field_simp] at hm hg
  have ht := mass_loss_tail hd h.even ha hu (by linarith [pi_pos]) (le_refl 0)
    (by norm_num) (by unfold cutRate; positivity : 0 < cutRate (mass k)) h.first_phi
  simp only [combined,zero_mul,add_zero] at ht
  have hf := gain_inversion h.even hd
  have hx := bracket_area hp (gainIntegrand k)
  have hi := sub_arc hf.integrable le_rfl (by positivity : 0 ≤ π/4) (by linarith [pi_pos])
  rw [hf.normalize,← integral_add_adjacent_intervals hi
      (sub_arc hf.integrable (by positivity) (by linarith [pi_pos]) le_rfl),
    ← integral_add_adjacent_intervals (sub_arc hf.integrable le_rfl ha.le (by linarith [pi_pos]))
      (sub_arc hf.integrable ha.le hu (by linarith [pi_pos]))] at hx
  apply le_of_mul_le_mul_right _ area_pos
  linarith only [hm,hg,hx,mid_sin_cost hp ha h.angle.2.1 h.cutoff.1 h.cutoff.2,h.end_gain,one_area,
    mul_le_mul_of_nonneg_left ht (sqrt_nonneg (mass k)),
    mul_le_mul_of_nonneg_right (wallis_flat h.large) area_pos.le]

end MidData
end
end Halfspace.Two.Test
