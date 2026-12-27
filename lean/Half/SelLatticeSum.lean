import Half.SelLattice

/-! # Summing the positive cells and the origin cell -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter
noncomputable section

lemma round_measurable : Measurable (round : ℝ → ℤ) := by
  simp_rw [show (round : ℝ → ℤ) = fun x : ℝ => ⌊x+1/2⌋ from funext round_eq]
  fun_prop

lemma offset_measurable (u : ℝ) : Measurable (offset u) := by
  have h := round_measurable.comp (show Measurable (fun z : ℝ => z*u) by fun_prop)
  have hc : Measurable (fun j : ℤ => (j:ℝ)) := measurable_of_countable _
  exact measurable_id.sub ((hc.comp h).div_const u)

lemma inv_sq_int {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℝ => 1/z^2) (Set.Ioi R) := by
  refine (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) hR).congr_fun
    (fun z hz => ?_) measurableSet_Ioi
  change z ^ (-2:ℝ) = _
  rw [rpow_neg (hR.trans hz).le, rpow_two, one_div]

lemma lattice_int {τ R : ℝ} (ht : 0 < τ) (hR : 0 < R) (u : ℝ) :
    IntegrableOn (lattice τ u) (Set.Ioi R) := by
  have hm : Measurable (lattice τ u) :=
    (measurable_const.mul ((offset_measurable u).pow_const 2)).exp.div (by fun_prop)
  refine Integrable.mono' (inv_sq_int hR) hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_eq_abs, lattice, abs_of_nonneg (by positivity : 0 ≤ exp _ / z^2)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

def originCost (τ R : ℝ) := exp (-τ*R^2)/(2*τ*R^3)

lemma lattice_origin {τ R u : ℝ} (ht : 0 < τ) (hR : 0 < R)
    {E : Set ℝ} (hm : MeasurableSet E) (hE : E ⊆ Set.Ioi R)
    (he : ∀ z ∈ E, round (z*u) = 0) :
    (∫ z in E, lattice τ u z) ≤ originCost τ R := by
  have hi := (monomial_int ht 1).div_const (R^3)
  calc
    _ ≤ ∫ z in E, monomial τ 1 z / R^3 := by
      refine setIntegral_mono_on ((lattice_int ht hR u).mono_set hE) hi.integrableOn hm ?_
      intro z hz
      have hr : R < z := hE hz
      have hp := hR.trans hr
      rw [lattice, offset, he z hz, Int.cast_zero, zero_div, sub_zero, monomial, pow_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ exp (-τ*z^2)*z^3 := by gcongr
        _ = _ := by ring
    _ ≤ ∫ z in Set.Ioi R, monomial τ 1 z / R^3 := by
      refine setIntegral_mono_set hi.integrableOn ?_ hE.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have := hR.trans hz
      change 0 ≤ monomial τ 1 z / R^3
      unfold monomial
      positivity
    _ = _ := by rw [integral_div, moment_tail ht, originCost]; ring

def latticeCost (τ u : ℝ) :=
  √(π/τ)*u^2*(π^2/6) + (4*√(π/τ)/τ)*u^4*(π^4/90)

theorem lattice_sum {τ R u : ℝ} (ht : 0 < τ) (hR : 0 < R) (hu : 0 < u) :
    (∫ z in Set.Ioi R, lattice τ u z) ≤ latticeCost τ u + originCost τ R := by
  let E := fun j : ℕ => Set.Ioi R ∩ {z : ℝ | round (z*u) = (j:ℤ)}
  have hm (j : ℕ) : MeasurableSet (E j) :=
    measurableSet_Ioi.inter ((round_measurable.comp
      (show Measurable (fun z : ℝ => z*u) by fun_prop)) (measurableSet_singleton _))
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    have h : (i:ℤ) = (j:ℤ) := hi.2.symm.trans hj.2
    exact hij (by exact_mod_cast h)
  have he : (⋃ j, E j) = Set.Ioi R := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left) ?_
    intro z hz
    have h := hR.trans hz
    have hn : 0 ≤ round (z*u) := by rw [round_eq]; exact Int.floor_nonneg.mpr (by positivity)
    exact Set.mem_iUnion.mpr ⟨(round (z*u)).toNat, hz, (Int.toNat_of_nonneg hn).symm⟩
  have hi := lattice_int ht hR u
  have hs := hasSum_integral_iUnion hm hd (show IntegrableOn (lattice τ u) (⋃ j, E j) by rwa [he])
  rw [he] at hs
  have hb := ((hasSum_zeta_two.mul_left (√(π/τ)*u^2)).add
    (hasSum_zeta_four.mul_left (4*√(π/τ)/τ*u^4))).add
      (hasSum_ite_eq (0:ℕ) (originCost τ R))
  refine hasSum_le (fun j => ?_) hs hb
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, mul_zero, add_zero, ite_true, zero_add]
    exact lattice_origin ht hR (hm 0) Set.inter_subset_left (fun z hz => hz.2)
  · rw [ite_eq_right hj.ne', add_zero]
    exact lattice_cell ht hu hj (hm j) (fun z hz => hR.trans hz.1) (fun z hz => hz.2)
      (hi.mono_set Set.inter_subset_left)

end
end Halfspace.Two.Sel
