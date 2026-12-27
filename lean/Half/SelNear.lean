import Half.SelBudget

/-! # Reduction to the cost of positive near cells -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Finset
noncomputable section
variable {n : ℕ}

def live (a : Fin n → ℝ) (T b D : ℝ) :=
  Set.Ioi D ∩ {z | b*z < T} ∩ {z | 0 < product a z}

def nearSet (a : Fin n → ℝ) (T b D L : ℝ) :=
  live a T b D ∩ {z | distSq a z ≤ L^2}

lemma live_measurable (a : Fin n → ℝ) (T b D : ℝ) : MeasurableSet (live a T b D) :=
  (measurableSet_Ioi.inter (measurableSet_lt (by fun_prop) measurable_const)).inter
    (measurableSet_lt measurable_const (product_continuous a).measurable)

lemma distSq_measurable (a : Fin n → ℝ) : Measurable (distSq a) := by
  rw [show distSq a = fun z => ∑ i, a i^2*offset (a i) z^2 from funext (weighted_distSq a)]
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul ((offset_measurable (a i)).pow_const 2)

lemma near_measurable (a : Fin n → ℝ) (T b D L : ℝ) : MeasurableSet (nearSet a T b D L) :=
  (live_measurable a T b D).inter (measurableSet_le (distSq_measurable a) measurable_const)

lemma live_integral (a : Fin n → ℝ) {T : ℝ} (ht : 0 < T) (b D : ℝ) :
    (∫ z in Set.Ioi D, tailAt a T b z) = ∫ z in live a T b D, tailAt a T b z := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun _ hz => hz.1.1) ?_
  intro z hz
  by_cases hp : 0 < product a z
  · have hu : ¬ b*z/T < 1 := fun h => hz.2 ⟨⟨hz.1, (div_lt_one ht).mp h⟩, hp⟩
    rw [tailAt, kernel, weight, ite_eq_right (show ¬(0<b*z/T ∧ b*z/T<1) from fun h => hu h.2),
      zero_div, zero_mul]
  · rw [tailAt, max_eq_right (le_of_not_gt hp), mul_zero]

theorem tail_split {a : Fin n → ℝ} (ha : dot a a = 1) {T b D τ L h H B : ℝ}
    (ht : 0 < T) (hb : 0 < b) (he : beta a = b^2) (hD : 0 < D)
    (hτ : 0 < τ) (hu : τ ≤ π^2/2) (hh : 0 < h) (hB : h ≤ B)
    (hm : 2*B^2 ≤ τ) (hl : h^4 ≤ beta a)
    (h₀ : ∀ i, 0 ≤ a i) (hH : ∀ i, a i ≤ H)
    (hcut : live a T b D ⊆ Set.Ioi (1/(2*h))) :
    (∫ z in Set.Ioi D, tailAt a T b z) ≤
      (∫ z in nearSet a T b D L, tailAt a T b z) + weakCost (1/4) H B τ L := by
  have hi : IntegrableOn (tailAt a T b) (live a T b D) :=
    (tail_int a ht hb hD).mono_set fun _ hz => hz.1.1
  let S := {z | distSq a z ≤ L^2}
  have hS : MeasurableSet S := measurableSet_le (distSq_measurable a) measurable_const
  rw [live_integral a ht, ← integral_inter_add_sdiff hS hi]
  refine add_le_add le_rfl ?_
  have hf := far ha envelope (by norm_num) ht hb he hτ hu hh hB hm hl h₀ hH
    ((live_measurable a T b D).diff hS)
    (fun z hz => hcut hz.1) (L := L) (fun z hz => le_of_not_ge hz.2)
  refine le_trans ?_ hf.2
  refine setIntegral_mono_on (hi.mono_set Set.sdiff_subset) hf.1
    ((live_measurable a T b D).diff hS) ?_
  intro z hz
  exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (kernel_nonneg _ _)

/-- Normalized budget for the near set. The central interval ends at D,
and the positive tail may start later, at 1/(2h). -/
theorem select_of_near {rows : List ContactRow} {a : Fin n → ℝ} (ha : dot a a = 1)
    {T b D R β τ L h H B N : ℝ} (ht : 0 < T) (hb : 0 < b) (he : beta a = b^2)
    (hβ : b^2 ≤ β) (hR : 0 < R) (hD : R ≤ D) (hs : b*D/T ≤ 1/4)
    (hc : ∀ i, D*|a i| ≤ 1/2)
    (hτ : 0 < τ) (hu : τ ≤ π^2/2) (hh : 0 < h) (hB : h ≤ B)
    (hm : 2*B^2 ≤ τ) (hl : h^4 ≤ beta a)
    (h₀ : ∀ i, 0 ≤ a i) (hH : ∀ i, a i ≤ H)
    (hcut : live a T b D ⊆ Set.Ioi (1/(2*h)))
    (hnear : ¬ Contact rows a → (∫ z in nearSet a T b D L, tailAt a T b z) ≤ kappa*N)
    (hcost : kappa*N + weakCost (1/4) H B τ L + truncation β R + kappa/(3*T^2) ≤
      kappa*fullGain (b^2)) :
    Selects rows a := by
  intro hF
  by_contra hn
  have hne := hnear hn
  have ht' := tail_split ha ht hb he (hR.trans_le hD) hτ hu hh hB hm hl h₀ hH hcut (L := L)
  have hg := integrated_gain ha ht hb he hβ hR hD hs hc
  have hneg : (F a - kappa)/b^2 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hF) (by positivity)
  linarith only [hne, ht', hg, hneg, hcost]

end
end Halfspace.Two.Sel
