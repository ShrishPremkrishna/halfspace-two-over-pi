import Half.SelGreedy
import Half.SelSwitch

/-! # Origin and floor comparison for the ordered-cell certificates

Use the first comparison, retaining the exact product up to D.
All terms integrated separately below are integrable. -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {T b D L : ℝ}

def originAt (a : Fin n → ℝ) (T b D z : ℝ) :=
  reference b z * normal z - kernel weight T (b*z) * (if z ≤ D then product a z else 0)

def floorAt (a : Fin n → ℝ) (T b L z : ℝ) :=
  kernel weight T (b*z) * min (dropCost (L^2)) (max (product a z) 0)

def excessAt (a : Fin n → ℝ) (T b L z : ℝ) :=
  kernel weight T (b*z) * max (product a z - dropCost (L^2)) 0

def excessSet (a : Fin n → ℝ) (T b D L : ℝ) :=
  Set.Ioi D ∩ {z | b*z < T} ∩ {z | dropCost (L^2) < product a z}

def credit (a : Fin n → ℝ) (T b D L : ℝ) :=
  (∫ z in Set.Ioi 0, originAt a T b D z) - ∫ z in Set.Ioi D, floorAt a T b L z

lemma excess_measurable (a : Fin n → ℝ) (T b D L : ℝ) : MeasurableSet (excessSet a T b D L) :=
  (measurableSet_Ioi.inter (measurableSet_lt (by fun_prop) measurable_const)).inter
    (measurableSet_lt measurable_const (product_continuous a).measurable)

lemma excess_near : excessSet a T b D L ⊆ nearSet a T b D L := by
  intro z hz
  have hp : dropCost (L^2) < product a z := hz.2
  refine ⟨⟨hz.1,(exp_pos _).trans hp⟩, ?_⟩
  change distSq a z ≤ L^2
  by_contra! h
  exact hp.not_ge ((le_abs_self _).trans ((gaussian a z).trans (drop_anti h.le)))

lemma excess_int (a : Fin n → ℝ) (ht : 0 < T) (hb : 0 < b) (hd : 0 < D) (L : ℝ) :
    IntegrableOn (excessAt a T b L) (Set.Ioi D) := by
  have hm : Measurable (excessAt a T b L) := (kernel_measurable T b).mul
    (((product_continuous a).measurable.sub measurable_const).max measurable_const)
  refine Integrable.mono' (tail_int a ht hb hd) hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [excessAt, norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg _ _) (le_max_right _ _))]
  exact mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_self _ (exp_pos _).le) le_rfl) (kernel_nonneg _ _)

lemma split_floor (a : Fin n → ℝ) (T b L z : ℝ) :
    tailAt a T b z = floorAt a T b L z + excessAt a T b L z := by
  have h : 0 ≤ dropCost (L^2) := (exp_pos _).le
  rw [tailAt, floorAt, excessAt, ← mul_add]
  congr 1
  rcases le_total (product a z) (dropCost (L^2)) with hp|hp
  · rw [min_eq_right (max_le hp h), max_eq_right (sub_nonpos.mpr hp), add_zero]
  · rw [max_eq_left (h.trans hp), min_eq_left hp, max_eq_left (sub_nonneg.mpr hp)]
    ring

lemma floor_int (a : Fin n → ℝ) (ht : 0 < T) (hb : 0 < b) (hd : 0 < D) (L : ℝ) :
    IntegrableOn (floorAt a T b L) (Set.Ioi D) := by
  refine ((tail_int a ht hb hd).sub (excess_int a ht hb hd L)).congr_fun ?_ measurableSet_Ioi
  intro z _
  rw [Pi.sub_apply, split_floor, add_sub_cancel_right]

lemma excess_integral (a : Fin n → ℝ) (ht : 0 < T) (b D L : ℝ) :
    (∫ z in Set.Ioi D, excessAt a T b L z) = ∫ z in excessSet a T b D L, excessAt a T b L z := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun _ hz => hz.1.1) ?_
  intro z hz
  by_cases hp : dropCost (L^2) < product a z
  · have hu : ¬ b*z/T < 1 := fun hh => hz.2 ⟨⟨hz.1,(div_lt_one ht).mp hh⟩,hp⟩
    rw [excessAt, kernel, weight, ite_eq_right (show ¬(0<b*z/T ∧ b*z/T<1) from fun h => hu h.2),
      zero_div, zero_mul]
  · rw [excessAt, max_eq_right (sub_nonpos.mpr (le_of_not_gt hp)), mul_zero]

lemma origin_int (a : Fin n → ℝ) (ht : 0 < T) (hb : 0 < b) (hd : 0 < D) :
    IntegrableOn (originAt a T b D) (Set.Ioi 0) := by
  let g := fun z => kernel weight T (b*z) * product a z
  have hg : IntegrableOn g (Set.Ioi D) := by
    refine Integrable.mono' ((inv_sq_int hd).const_mul (1/4/b^2))
      ((kernel_measurable T b).mul (product_continuous a).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hp : |product a z| ≤ 1 := by
      rw [product, abs_prod]
      exact prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => abs_cos_le_one _)
    unfold g
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _), ← mul_div_assoc, mul_one]
    exact (mul_le_of_le_one_right (kernel_nonneg _ _) hp).trans (kernel_le envelope ht hb (hd.trans hz))
  have hi : IntegrableOn ((Set.Ioi D).indicator g) (Set.Ioi 0) :=
    (hg.integrable_indicator measurableSet_Ioi).integrableOn
  refine (((balance_int a ht hb).1.sub (price_int T)).add hi).congr_fun ?_ measurableSet_Ioi
  intro z _
  by_cases h : z ≤ D
  · simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_of_notMem
      (show z ∉ Set.Ioi D from not_lt.mpr h), originAt, balance, ite_eq_left h]
    ring
  simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_of_mem
    (show z ∈ Set.Ioi D from lt_of_not_ge h), g, originAt, balance, ite_eq_right h]
  ring

theorem excess_comparison (a : Fin n → ℝ) (ht : 0 < T) (hb : 0 < b) (hd : 0 < D) (L : ℝ) :
    credit a T b D L - (∫ z in excessSet a T b D L, excessAt a T b L z) ≤ (F a-kappa)/b^2 := by
  let f := fun z => originAt a T b D z - balance a T b z + price T z
  have hf : IntegrableOn f (Set.Ioi 0) :=
    ((origin_int a ht hb hd).sub (balance_int a ht hb).1).add (price_int T)
  have hz : (∫ z in Set.Ioi 0, f z) = ∫ z in Set.Ioi D, f z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ioi_subset_Ioi hd.le) ?_
    intro z h
    simp only [f, originAt, balance, ite_eq_left (show z ≤ D from le_of_not_gt h.2)]
    ring
  have hh : (∫ z in Set.Ioi 0, f z) ≤ ∫ z in Set.Ioi D, tailAt a T b z := by
    rw [hz]
    refine setIntegral_mono_on (hf.mono_set (Set.Ioi_subset_Ioi hd.le))
      (tail_int a ht hb hd) measurableSet_Ioi ?_
    intro z h
    simp only [f, originAt, balance, ite_eq_right (show ¬ z ≤ D from not_le.mpr h), tailAt]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left (product a z) 0)
      (kernel_nonneg T (b*z))]
  obtain ⟨hi,hc⟩ := balance_int a ht hb
  unfold f at hh
  rw [integral_add ((origin_int a ht hb hd).sub' hi) (price_int T),
    integral_sub (origin_int a ht hb hd) hi, price_total] at hh
  simp only [split_floor a T b L] at hh
  rw [integral_add (floor_int a ht hb hd L) (excess_int a ht hb hd L),
    excess_integral a ht] at hh
  unfold credit
  linarith only [hh,hc]

theorem select_of_excess {rows : List ContactRow} {C : ℝ} (ht : 0 < T) (hb : 0 < b)
    (hd : 0 < D) (hc : kappa*C ≤ credit a T b D L)
    (he : ¬ Contact rows a → (∫ z in excessSet a T b D L, excessAt a T b L z) ≤ kappa*C) :
    Selects rows a := by
  intro hF
  by_contra hn
  have hneg : (F a-kappa)/b^2 < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hF) (by positivity)
  linarith only [hc, he hn, excess_comparison a ht hb hd L, hneg]

end
end Halfspace.Two.Sel
