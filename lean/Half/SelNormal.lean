import Half.SelKernel

/-! # The Gaussian reference integral for the selection kernel -/
namespace Halfspace.Two.Sel
open Real MeasureTheory Filter Topology
noncomputable section
variable {n : ℕ}

lemma normal_bounds (z : ℝ) :
    0 ≤ 1 - normal z ∧ 1 - normal z ≤ 1 ∧ 1 - normal z ≤ (π^2/2)*z^2 := by
  unfold normal
  refine ⟨sub_nonneg.mpr (exp_le_one_iff.mpr ?_), by linarith [exp_pos (-(π^2/2)*z^2)],
    by linarith [add_one_le_exp (-(π^2/2)*z^2)]⟩
  exact mul_nonpos_of_nonpos_of_nonneg (by have := sq_nonneg π; linarith) (sq_nonneg _)

lemma normal_integrable : IntegrableOn (fun z => (1-normal z) / z^2) (Set.Ioi 0) := by
  refine div_sq_integrable (C := 1 + π^2/2) (by unfold normal; fun_prop) (fun z => ?_) (fun z => ?_)
  · rw [abs_of_nonneg (normal_bounds z).1]
    linarith [(normal_bounds z).2.1, sq_nonneg π]
  · rw [abs_of_nonneg (normal_bounds z).1]
    linarith [(normal_bounds z).2.2, sq_nonneg z]

lemma normal_integral :
    (∫ z in Set.Ioi 0, (1-normal z) / z^2) = π^2 * (√(2/π)/2) := by
  let g := fun z => (1-normal z) / z
  have hc : ContinuousWithinAt g (Set.Ici 0) 0 := by
    have ht : Tendsto g (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun z : ℝ => π^2/2 * |z|) (fun z => ?_)
        (by simpa using (show Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0) from tendsto_id).abs.const_mul (π^2/2))
      rw [norm_eq_abs, show g z = _ from rfl, abs_div, abs_of_nonneg (normal_bounds z).1]
      rcases eq_or_ne z 0 with rfl|hz
      · simp
      rw [div_le_iff₀ (abs_pos.mpr hz), mul_assoc, ← sq, sq_abs]
      exact (normal_bounds z).2.2
    exact (show ContinuousAt g 0 by simpa [ContinuousAt, g] using ht).continuousWithinAt
  have ht : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun z : ℝ => 1 / |z|) (fun z => ?_) ?_
    · rw [norm_eq_abs, show g z = _ from rfl, abs_div, abs_of_nonneg (normal_bounds z).1]
      exact div_le_div_of_nonneg_right (normal_bounds z).2.1 (abs_nonneg _)
    · simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_abs_atTop_atTop (G := ℝ)))
  have hd (z : ℝ) (hz : z ∈ Set.Ioi (0:ℝ)) :
      HasDerivAt g (π^2 * normal z - (1 - normal z) / z^2) z := by
    have hn : HasDerivAt normal (-(π^2/2)*(2*z)*normal z) z := by
      have h := ((hasDerivAt_pow 2 z).const_mul (-(π^2/2))).exp
      unfold normal
      refine h.congr_deriv ?_
      simp
      ring
    have h := (hn.const_sub 1).div (hasDerivAt_id z) (show id z ≠ 0 from ne_of_gt hz)
    refine h.congr_deriv ?_
    simp only [id_eq]
    have h0 : 0 < z := hz
    field_simp
  have hi : IntegrableOn normal (Set.Ioi 0) :=
    integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity : 0 < π^2/2)
  have hf := integral_Ioi_of_hasDerivAt_of_tendsto
    (f' := fun z => π^2 * normal z - (1-normal z)/z^2) hc hd
    ((hi.const_mul _).sub normal_integrable) ht
  have he : (∫ z in Set.Ioi 0, normal z) = √(2/π)/2 := by
    unfold normal
    rw [integral_gaussian_Ioi, show π / (π^2/2) = 2/π by field_simp]
  rw [integral_sub (hi.const_mul _) normal_integrable, integral_const_mul, he] at hf
  simp only [g, div_zero, sub_zero, sub_eq_zero] at hf
  exact hf.symm


lemma reference_moment (b : ℝ) :
    IntegrableOn (fun z => reference b z * (1 - normal z)) (Set.Ioi 0) ∧
    (∫ z in Set.Ioi 0, reference b z * (1 - normal z)) = √(2/π) / b^2 := by
  have he : (fun z => reference b z * (1 - normal z)) =
      fun z => (2/(π*b)^2) * ((1-normal z) / z^2) := by
    funext z
    rw [reference, mul_pow (π*b)]
    ring
  rw [he, integral_const_mul, normal_integral]
  refine ⟨normal_integrable.const_mul _, ?_⟩
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  field_simp

/-- Reduce the first integral comparison to two scalar kernel facts
at a single scale. The Gaussian identity needs no extra hypothesis. -/
theorem comparison_of_scalar {w : ℝ → ℝ} (hw : Minorizes w)
    (hc : IntegrableOn (fun s => w s - reference 1 s) (Set.Ioi 0))
    (hc0 : (∫ s in Set.Ioi 0, w s - reference 1 s) = 0)
    (a : Fin n → ℝ) {T b : ℝ} (ht : 0 < T) (hb : 0 < b) :
    (∫ z in Set.Ioi 0, reference b z * (normal z - product a z) -
      (kernel w T (b*z) - reference b z) * product a z) ≤ (F a - √(2/π)) / b^2 := by
  let g := fun s => w s - reference 1 s
  have hbt := div_pos hb ht
  have he : (fun z => kernel w T (b*z) - reference b z) =
      fun z => g (z*(b/T)) / T ^ 2 := by
    funext z
    unfold g kernel reference
    rw [show b*z/T = z*(b/T) by ring, sub_div]
    congr 1
    rcases eq_or_ne z 0 with rfl|hz
    · simp
    field_simp
  refine comparison hw a ht hb ?_ ?_ (reference_moment b).1 (reference_moment b).2
  · rw [he]
    have hi := integrableOn_Ioi_comp_mul_right_iff g 0 hbt
    rw [zero_mul] at hi
    exact (hi.mpr hc).div_const _
  · rw [he, integral_div, integral_comp_mul_right_Ioi g 0 hbt, zero_mul]
    change (b/T)⁻¹ • (∫ s in Set.Ioi 0, w s - reference 1 s) / T^2 = 0
    rw [hc0, smul_zero, zero_div]

end
end Halfspace.Two.Sel
