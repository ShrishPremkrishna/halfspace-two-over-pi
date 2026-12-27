import Half.TestSingle

/-! # Central and shifted distance bounds valid on every arc -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {t z R : ℝ}

lemma dpi_closest (t : ℝ) (j : ℤ) : dpi t ≤ |t-π*j| := by
  have he (m : ℤ) : |t-π*m| = π * |t/π-m| := by
    rw [show t-π*m = π*(t/π-m) by field_simp,abs_mul,abs_of_pos pi_pos]
  rw [dpi,he,he]
  exact mul_le_mul_of_nonneg_left (round_le _ _) pi_pos.le

lemma dpi_quartic (t : ℝ) : t^2-0.172*t^4 ≤ dpi t^2 := by
  let j := round (t/π)
  let p := π*(j:ℝ)
  change _ ≤ |t-p|^2
  rw [sq_abs]
  by_cases hj : j = 0
  · simp [p,hj]; positivity
  have hπ : π ≤ |p| := by
    rw [show p = π*(j:ℝ) from rfl,abs_mul,abs_of_pos pi_pos]
    exact le_mul_of_one_le_right pi_pos.le (by exact_mod_cast Int.one_le_abs hj)
  have hp : 3.14^2 ≤ p^2 := by
    rw [← sq_abs p]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d4]) 2
  have hu : 27 ≤ 16*0.172*p^2 := by linarith only [hp]
  apply le_of_mul_le_mul_left _ (show 0 < 16*p^2 by linarith)
  have hs : 0 ≤ (3*t-2*p)^2 * ((t+2*p)^2 + 2*t^2) := by positivity
  linarith only [hs,mul_le_mul_of_nonneg_right hu (show 0 ≤ t^4 by positivity)]

lemma distance_central (hr : ∑ i, vec k i ^ 4 ≤ R*mass k) (t : ℝ) :
    (1-0.172*R*t^2)*mass k*t^2 ≤ distanceSq (t • vec k) := by
  rw [distance_eq]
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => dpi_quartic ((t • vec k) i))
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,sum_sub_distrib,← mul_sum,← dot_self_eq]
  unfold mass at *
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 0.172*t^4 by positivity)]

lemma distance_min (b : Fin n → ℝ) (m : Fin n → ℤ) :
    distanceSq b ≤ dot (b-π • vec m) (b-π • vec m) := by
  rw [distance_eq,dot_self_eq]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs ((b-π • vec m) i)]
  exact pow_le_pow_left₀ (dpi_nonneg _) (dpi_closest _ (m i)) _

lemma distance_shift (b : Fin n → ℝ) (hv : dot v v = 1) (hz : 0 ≤ z) :
    (max 0 (√(distanceSq b)-z))^2 ≤ distanceSq (b+z • v) := by
  let m := nearest (b+z • v)
  let w := b+z • v-π • vec m
  have hd : 0 ≤ dot w w := dot_self_nonneg _
  have he : √(distanceSq b) ≤ √(dot w w)+z := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,(distance_min b m).trans ?_⟩
    rw [show b-π • vec m = w-z • v by unfold w; abel,dot_sub_self,dot_smul_right,
      dot_smul_left,dot_smul_right,hv,add_sq,sq_sqrt hd]
    have h := (neg_le_abs _).trans (abs_dot_le (a := w) (b := v))
    rw [hv,sqrt_one] at h
    linarith only [mul_le_mul_of_nonneg_left h hz]
  exact (pow_le_pow_left₀ (le_max_left _ _)
    (max_le (sqrt_nonneg _) (sub_le_iff_le_add.mpr he)) 2).trans_eq (sq_sqrt hd)

lemma shift_gaussian (b : Fin n → ℝ) (hv : dot v v = 1) (hz : 0 ≤ z) :
    |phi (b+z • v)| ≤ bell (max 0 (√(distanceSq b)-z)) :=
  (distance_bound _).trans (exp_le_exp.mpr (by linarith only [distance_shift b hv hz]))

lemma exp_delete : exp ((π/2)^2/2) ≤ 3.44 := by
  have ht : (π/2)^2/2 ≤ 1+64*(0.2338/64) := by
    nlinarith only [pi_lt_d6,pi_pos]
  refine (exp_le_exp.mpr ht).trans ?_
  rw [exp_add,show (64:ℝ) = ((64:ℕ):ℝ) by norm_num,exp_natCast_mul]
  refine (mul_le_mul exp_one_lt_d9.le
    (pow_le_pow_left₀ (exp_pos _).le
      (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.2338/64) (by norm_num)) 64)
    (by positivity) (by norm_num)).trans ?_
  norm_num

end
end Halfspace.Two.Test
