import Half.TestInversion
import Half.TestMinorant

/-! # A scalar comparison for the uniform test

On the outer arcs the unshifted mass enters with the opposite sign
from the first-moment loss. Keep those terms together, so the mass
bound itself is only required at the center.
-/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {f : ℝ → ℝ} {x z J B : ℝ}

def bracket (k : Fin n → ℤ) (f : ℝ → ℝ) :=
  normFactor k * (2/π) * ∫ t in (0:ℝ)..π/2, f t

lemma HalfIntegral.normalize (h : HalfIntegral f x) (k : Fin n → ℤ) :
    bracket k f = normFactor k * x := by
  rw [bracket,h.value]
  field_simp

lemma probability_inversion (hd : 0 < mass k) (he : EvenForm k) :
    HalfIntegral (fun t => phi (t • vec k)) (prob k) := by
  have hc := continuous_phi (vec k)
  refine ⟨hc.intervalIntegrable _ _,?_⟩
  have h := rescale hd phi
  rw [first_half (continuous_phi (unitBlock k)) (by intro t; simp [phi]) _,
    first_half hc (by intro t; simp [phi]) _,normalized_phi hd he] at h
  apply mul_left_cancel₀ (show 2*√(mass k) ≠ 0 by positivity)
  linarith only [h,congrArg (· * prob k) (scale_area hd)]

lemma wallis_flat (hd : 162 ≤ mass k) :
    mass k - 0.251 ≤ normFactor k * (mass k * pm (mass k)) := by
  have hp : 0 < mass k := by linarith
  have hn := norm_pos hp
  have hw := Rw_pm (show 1 < mass k by linarith)
  have hu : Rw (mass k) ≤ mass k + 0.502 := by
    unfold Rw
    have hh : 1/(8*(mass k+1/2)) ≤ 0.002 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have he := hw.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  have hpm : 0 ≤ pm (mass k) := pm_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_sq hp,mul_pow]
  apply le_of_mul_le_mul_left _ (show 0 < mass k + 0.502 by positivity)
  rw [div_le_iff₀ pi_pos] at he
  have hq := mul_le_mul_of_nonneg_left he (show 0 ≤ mass k ^ 3 / 2 by positivity)
  have ht : (mass k+0.502)*(mass k-0.251)^2 ≤ mass k^3 := by
    linarith only [hd]
  linarith only [hq,ht]

def combined (k : Fin n → ℤ) (c t : ℝ) :=
  gainIntegrand k t + c * phi (t • vec k)

lemma combined_lower (hd : 162 ≤ mass k) (he : EvenForm k) (c : ℝ) :
    mass k - 0.251 + bracket k (combined k c) ≤
      normFactor k * F (vec k) + c * (normFactor k * prob k) := by
  have h := ((gain_inversion he (by linarith)).add
    ((probability_inversion (by linarith) he).scale c)).normalize k
  unfold combined
  rw [h]
  linarith only [wallis_flat hd]

lemma target_upper (hd : 0 < mass k) (t : ℝ) :
    normFactor k * √((mass k+t^2)*(2/π)) ≤ mass k + t^2/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_sq hd,sq_sqrt (by positivity)]
  field_simp
  nlinarith only [sq_nonneg (t^2)]

lemma uniform_test (hd : 162 ≤ mass k) (he : EvenForm k)
    (hz : 0 < z) (hj : 0 ≤ J) (hb : 0 ≤ B)
    (hshift : ∀ v, dot (vec k) v = 0 → dot v v = 1 → shifted k v z ≤ J)
    (hdrift : ∀ v, dot (vec k) v = 0 → dot v v = 1 → -B ≤ bracket k (driftIntegrand k v))
    (hgain : 0.496 + 0.70/(0.725*z)*J + 0.70*B <
      bracket k (combined k (0.70/(0.725*z)))) : Stable k 0.70 := by
  have hp : 0 < mass k := by linarith
  have hn := norm_pos hp
  let Y := ((normFactor k * prob k - J)/(0.725*z) - B)/normFactor k
  refine radial (Y := Y) hp (by norm_num) le_rfl ?_ ?_ ?_
  · intro h
    unfold Y
    rw [prob_zero h,mul_zero,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans hb))
      hn.le
  · apply lt_of_mul_lt_mul_left _ hn.le
    apply lt_of_le_of_lt (target_upper hp _)
    have h := combined_lower hd he (0.70/(0.725*z))
    have hy : normFactor k * (0.70 * Y) =
        0.70/(0.725*z)*(normFactor k * prob k-J) - 0.70*B := by
      unfold Y
      field_simp
    rw [mul_add,hy]
    linarith only [h,hgain]
  intro v ho hv
  have hu := tied_mono (k := k) fun x _ => simple_minorant (z*lin v x)
  simp only [abs_mul,abs_of_pos hz,← mul_assoc] at hu
  rw [tied_sub,tied_mul] at hu
  change normFactor k * prob k - shifted k v z ≤ 0.725*z * tied k (fun x => |lin v x|) at hu
  have hy := (div_le_iff₀ (show 0 < 0.725*z by positivity)).mpr
    (show normFactor k * prob k - J ≤ tied k (fun x => |lin v x|) * (0.725*z) by
      linarith only [hu,hshift v ho hv])
  have ht := hdrift v ho hv
  rw [(drift_inversion he v).normalize] at ht
  unfold Y
  rw [div_le_iff₀ hn]
  unfold tied at hy
  linarith only [ht,hy]

end
end Halfspace.Two.Test
