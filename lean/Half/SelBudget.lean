import Half.SelTruncate

/-! # Comparing the integrated central gain with the positive tail -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter Finset
noncomputable section
variable {n : ℕ}

def tailAt (a : Fin n → ℝ) (T b z : ℝ) :=
  kernel weight T (b*z) * max (product a z) 0

lemma tail_nonneg (a : Fin n → ℝ) (T b z : ℝ) : 0 ≤ tailAt a T b z :=
  mul_nonneg (kernel_nonneg _ _) (le_max_right _ _)

lemma tail_int (a : Fin n → ℝ) {T b D : ℝ} (ht : 0 < T) (hb : 0 < b) (hD : 0 < D) :
    IntegrableOn (tailAt a T b) (Set.Ioi D) := by
  have hm : Measurable (tailAt a T b) :=
    (kernel_measurable T b).mul ((product_continuous a).measurable.max measurable_const)
  refine Integrable.mono' ((inv_sq_int hD).const_mul (1/4/b^2)) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hp : product a z ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [product, abs_prod]
    exact prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => abs_cos_le_one _)
  rw [norm_eq_abs, abs_of_nonneg (tail_nonneg a T b z), tailAt, ← mul_div_assoc, mul_one]
  exact (mul_le_of_le_one_right (kernel_nonneg _ _) (max_le hp zero_le_one)).trans
    (kernel_le envelope ht hb (hD.trans hz))

def price (T z : ℝ) := (2/3/T^2)*normal z

lemma price_int (T : ℝ) : IntegrableOn (price T) (Set.Ioi 0) :=
  (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity : 0 < π^2/2)).const_mul _

lemma price_total (T : ℝ) : (∫ z in Set.Ioi 0, price T z) = kappa/(3*T^2) := by
  unfold price
  rw [integral_const_mul, show (∫ z in Set.Ioi 0, normal z) = kappa/2 by
    simpa [bell] using bell_zero]
  ring

def balance (a : Fin n → ℝ) (T b z : ℝ) :=
  reference b z * (normal z - product a z) -
    (kernel weight T (b*z) - reference b z) * product a z + price T z

lemma scaled_correction {T b : ℝ} (ht : 0 < T) (hb : 0 < b) :
    IntegrableOn (fun z => kernel weight T (b*z) - reference b z) (Set.Ioi 0) := by
  have h := integrableOn_Ioi_comp_mul_right_iff correction 0 (div_pos hb ht)
  rw [zero_mul] at h
  have hi : IntegrableOn (fun z => correction (z*(b/T))/T^2) (Set.Ioi 0) :=
    (h.mpr correction_mean.1).div_const _
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro z hz
  have hp : 0 < z := hz
  simp only [correction, kernel, reference, show b*z/T = z*(b/T) by ring, sub_div]
  congr 1
  field_simp

lemma balance_int (a : Fin n → ℝ) {T b : ℝ} (ht : 0 < T) (hb : 0 < b) :
    IntegrableOn (balance a T b) (Set.Ioi 0) ∧
    (∫ z in Set.Ioi 0, balance a T b z) ≤ (F a - kappa)/b^2 + kappa/(3*T^2) := by
  have hi : IntegrableOn (fun z => reference b z * (normal z - product a z) -
      (kernel weight T (b*z) - reference b z) * product a z) (Set.Ioi 0) := by
    refine (((scaled minorant a ht hb).1.sub (scaled_correction ht hb)).sub
      (reference_moment b).1).congr_fun ?_ measurableSet_Ioi
    intro z _
    simp only [Pi.sub_apply]
    ring
  refine ⟨hi.add (price_int T), ?_⟩
  unfold balance
  rw [integral_add hi (price_int T), price_total]
  exact add_le_add (kernel_comparison a ht hb) le_rfl

lemma balance_lower (a : Fin n → ℝ) {T b z : ℝ} (ht : 0 < T) (hb : 0 < b) (hz : 0 < z) :
    kernel weight T (b*z) * (normal z - product a z) ≤ balance a T b z := by
  have hc : kernel weight T (b*z) - reference b z ≤ 2/3/T^2 := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (correction_le (show 0 < b*z/T by positivity)) (sq_nonneg T))
    unfold kernel correction reference
    rw [sub_div]
    congr 1
    field_simp
  unfold balance price
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ normal z from (exp_pos _).le)]

lemma balance_tail (a : Fin n → ℝ) {T b z : ℝ} (ht : 0 < T) (hb : 0 < b) (hz : 0 < z) :
    -tailAt a T b z ≤ balance a T b z := by
  refine le_trans ?_ (balance_lower a ht hb hz)
  rw [tailAt, ← mul_neg]
  have hn : 0 ≤ normal z := (exp_pos _).le
  exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (product a z) 0]) (kernel_nonneg _ _)

theorem integrated_gain {a : Fin n → ℝ} (ha : dot a a = 1) {T b D R β : ℝ}
    (ht : 0 < T) (hb : 0 < b) (he : beta a = b^2) (hβ : b^2 ≤ β)
    (hR : 0 < R) (hD : R ≤ D) (hs : b*D/T ≤ 1/4) (hu : ∀ i, D*|a i| ≤ 1/2) :
    kappa * fullGain (b^2) - truncation β R - (∫ z in Set.Ioi D, tailAt a T b z) ≤
      (F a - kappa)/b^2 + kappa/(3*T^2) := by
  have hp := hR.trans_le hD
  obtain ⟨hi,hc⟩ := balance_int a ht hb
  have hi₁ := hi.mono_set (show Set.Ioc 0 D ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self)
  have hi₂ := hi.mono_set (Set.Ioi_subset_Ioi hp.le)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hp.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi hi₁ hi₂] at hc
  rw [sub_eq_add_neg _ (∫ z in Set.Ioi D, tailAt a T b z), ← integral_neg]
  refine le_trans (add_le_add ((gain_truncated hb hβ hR hD).trans ?_) ?_) hc
  · refine setIntegral_mono_on (gain_int _).integrableOn hi₁ measurableSet_Ioc ?_
    intro z hz
    refine (gain_pointwise ha ht hb he hz.1 (le_trans ?_ hs) ?_).trans (balance_lower a ht hb hz.1)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz.2 hb.le) ht.le
    · intro i
      rw [abs_mul, abs_of_pos (mul_pos pi_pos hz.1), mul_assoc, div_eq_mul_one_div π 2]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hz.2 (abs_nonneg _)).trans
        (hu i)) pi_pos.le
  · exact setIntegral_mono_on (tail_int a ht hb hp).neg hi₂ measurableSet_Ioi
      fun _ hz => balance_tail a ht hb (hp.trans hz)

end
end Halfspace.Two.Sel
