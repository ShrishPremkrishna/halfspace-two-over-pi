import Half.TestSparseTest

/-! # Uniform endpoint costs for a block without ties

Charge the mass with coefficient 1.027. On the last 4.5 normalized
units this almost cancels the moment kernel, independently of signs.
-/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {t x y : ℝ}

lemma drift_one (k : Fin n → ℤ) (hv : dot v v = 1) (t : ℝ) :
    |driftProduct k v t| ≤ 1 := by
  refine (abs_Ex_le _).trans (le_trans (Ex_mono (G := fun x => (lin v x^2+1)/2) ?_) ?_)
  · intro x
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans ?_
    rw [← sq_abs]
    linarith only [sq_nonneg (|lin v x|-1)]
  rw [Ex_div,Ex_add,Ex_sq,hv,Ex_const]; norm_num

lemma phi_one (b : Fin n → ℝ) : |phi b| ≤ 1 := by
  rw [← phi_eq]
  exact (abs_Ex_le _).trans ((Ex_mono (G := fun _ => (1:ℝ)) (fun _ => abs_cos_le_one _)).trans_eq
    (Ex_const _))

lemma zero_mean_tail (hd : 400 ≤ mass k) (he : EvenForm k) :
    backArea k (fun t => -combined k 1.027 t) 0 4.5 ≤ 0.122 := by
  have hs : 20 ≤ √(mass k) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hi := (combined_integrable (by linarith : 1 < mass k) he 1.027).neg
  refine le_trans (back_cell (by linarith : 308 ≤ mass k) hi (C := 0.027)
    (by norm_num) (by norm_num) le_rfl ?_) (by norm_num)
  intro u hu _ _ hh
  have hu' : u ≤ 0.225 := by linarith only [hh,mul_le_mul_of_nonneg_right hs hu]
  have hc : 0.9746 ≤ cos u := by
    linarith only [one_sub_sq_div_two_le_cos (x := u),pow_le_pow_left₀ hu hu' 2]
  let t := π/2-u
  have hl : 1 ≤ 1.054*sin t^2 := by
    rw [show sin t = cos u from sin_pi_div_two_sub _]
    linarith only [pow_le_pow_left₀ (by norm_num) hc 2]
  have hr : sin t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one t) 2
  have hp : 0 < sin t^2 := by linarith only [hl]
  have hm : |1-1.027*sin t^2| ≤ 0.027*sin t^2 := by
    rw [abs_le]; constructor <;> linarith only [hl,hr]
  have hv : (1-1.027*sin t^2)*phi (t • vec k) ≤ 0.027*sin t^2 := (le_abs_self ((1-1.027*sin t^2)*phi (t • vec k))).trans
    (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (phi_one _)).trans hm)
  change -combined k 1.027 t ≤ 0.027
  unfold combined gainIntegrand
  have hdiv : -(0.027+1.027*phi (t • vec k)) ≤ (|cos t|^(mass k)-phi (t • vec k))/sin t^2 := by
    rw [le_div_iff₀ hp]
    linarith only [hv,show 0 ≤ |cos t|^(mass k) by positivity]
  linarith only [hdiv]

lemma zero_drift_cell (hd : 400 ≤ mass k) (he : EvenForm k) (hv : dot v v = 1)
    (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 4.5) :
    backArea k (fun t => -driftIntegrand k v t) x y ≤ (y-x)*(0.052*y) := by
  have hs : 20 ≤ √(mass k) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  refine back_cell (by linarith) (drift_inversion he v).integrable.neg hx hy hu ?_
  intro u hp ht _ hh
  have hn : 0 < |sin (π/2-u)| := abs_pos.mpr
    (sin_pos_of_pos_of_lt_pi (by linarith only [ht,pi_pos]) (by linarith only [hp,pi_pos])).ne'
  refine (neg_le_abs _).trans ?_
  rw [driftIntegrand,abs_div,abs_mul,div_le_iff₀ hn]
  refine (mul_le_of_le_one_left (abs_nonneg _) (drift_one k hv _)).trans
    ((reflected_trig hp ht).2.trans (mul_le_mul_of_nonneg_right ?_ hn.le))
  linarith only [hh,mul_le_mul_of_nonneg_right hs hp]

lemma zero_drift_tail (hd : 400 ≤ mass k) (he : EvenForm k) (hv : dot v v = 1) :
    backArea k (fun t => -driftIntegrand k v t) 0 4.5 ≤ 0.703 := by
  have hi : IntervalIntegrable (fun t => -driftIntegrand k v t) MeasureTheory.volume 0 (π/2) :=
    (drift_inversion he v).integrable.neg
  have hl : 308 ≤ mass k := by linarith
  rw [backArea_add (y := 3) hl hi le_rfl (by norm_num) (by norm_num) le_rfl,
    backArea_add (y := 1.5) hl hi le_rfl (by norm_num) (by norm_num) (by norm_num)]
  linarith only [zero_drift_cell hd he hv le_rfl (by norm_num : (0:ℝ) ≤ 1.5) (by norm_num),
    zero_drift_cell hd he hv (by norm_num) (by norm_num : (1.5:ℝ) ≤ 3) (by norm_num),
    zero_drift_cell hd he hv (by norm_num) (by norm_num : (3:ℝ) ≤ 4.5) le_rfl]

end
end Halfspace.Two.Test
