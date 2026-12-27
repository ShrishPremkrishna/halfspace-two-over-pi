import Half.SelWeak
import Half.SelBand

/-! # The integrated far tail, Select (4.2) -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Finset Filter
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ}

def Envelope (C : ℝ) := ∀ s : ℝ, 0 < s → weight s * s^2 ≤ C

lemma kernel_nonneg (T z : ℝ) : 0 ≤ kernel weight T z :=
  div_nonneg (weight_nonneg _) (sq_nonneg _)

lemma kernel_le {C T b z : ℝ} (hc : Envelope C) (ht : 0 < T) (hb : 0 < b)
    (hz : 0 < z) : kernel weight T (b*z) ≤ C/b^2 / z^2 := by
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), kernel]
  convert hc (b*z/T) (by positivity) using 1
  ring

lemma product_continuous (a : Fin n → ℝ) : Continuous (product a) := by
  unfold product
  fun_prop

lemma kernel_measurable (T b : ℝ) : Measurable (fun z => kernel weight T (b*z)) :=
  (measurable_weight.comp (show Measurable (fun z : ℝ => b*z/T) by fun_prop)).div_const _

lemma weak_majorant (ha : dot a a = 1) {C T b z τ L : ℝ} (hc : Envelope C)
    (hc₀ : 0 ≤ C) (ht : 0 < T) (hb : 0 < b) (hz : 0 < z)
    (hu : τ ≤ π^2/2) (hL : L^2 ≤ distSq a z) :
    kernel weight T (b*z) * |product a z| ≤
      (C/b^2 * exp (-(π^2/2-τ)*L^2)) * mixed τ a z := by
  refine (mul_le_mul (kernel_le hc ht hb hz) (far_pointwise ha hu hL)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold mixed lattice
  simp only [← mul_div_assoc, ← sum_div]
  ring

def weakCost (C H B τ L : ℝ) :=
  C * exp (-(π^2/2-τ)*L^2) * (cellCost τ H + zeroCost τ B)

/-- H controls individual coordinates. B bounds the scale h that specifies
the lower integration endpoint. They can differ in the small-moment region. -/
theorem far (ha : dot a a = 1) {C T b τ L h H B : ℝ} (hc : Envelope C)
    (hc₀ : 0 ≤ C) (ht : 0 < T) (hb : 0 < b) (he : beta a = b^2)
    (hτ : 0 < τ) (hu : τ ≤ π^2/2) (hh : 0 < h) (hB : h ≤ B)
    (hm : 2*B^2 ≤ τ) (hl : h^4 ≤ beta a)
    (h₀ : ∀ i, 0 ≤ a i) (hH : ∀ i, a i ≤ H)
    {E : Set ℝ} (hme : MeasurableSet E) (hE : E ⊆ Set.Ioi (1/(2*h)))
    (hL : ∀ z ∈ E, L^2 ≤ distSq a z) :
    IntegrableOn (fun z => kernel weight T (b*z) * |product a z|) E ∧
    (∫ z in E, kernel weight T (b*z) * |product a z|) ≤ weakCost C H B τ L := by
  let d := C/b^2 * exp (-(π^2/2-τ)*L^2)
  have hd : 0 ≤ d := by unfold d; positivity
  have hR : 0 < 1/(2*h) := by positivity
  have hi : IntegrableOn (fun z => d * mixed τ a z) (Set.Ioi (1/(2*h))) :=
    (mixed_int hτ hR a).const_mul d
  have hmj (z : ℝ) (hz : z ∈ E) : kernel weight T (b*z) * |product a z| ≤ d * mixed τ a z :=
    weak_majorant ha hc hc₀ ht hb (hR.trans (hE hz)) hu (hL z hz)
  have hf : IntegrableOn (fun z => kernel weight T (b*z) * |product a z|) E := by
    refine Integrable.mono' (hi.mono_set hE)
      ((kernel_measurable T b).mul (product_continuous a).abs.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hme] with z hz
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg _ _) (abs_nonneg _))]
    exact hmj z hz
  refine ⟨hf, (setIntegral_mono_on hf (hi.mono_set hE) hme hmj).trans ?_⟩
  refine (setIntegral_mono_set hi (Eventually.of_forall
    (fun z => mul_nonneg hd (mixed_nonneg τ a z))) hE.eventuallySubset).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mixed_bound ha hτ hh hB hm hl h₀ hH) hd).trans_eq ?_
  rw [he]
  unfold d weakCost
  field_simp

end
end Halfspace.Two.Sel
