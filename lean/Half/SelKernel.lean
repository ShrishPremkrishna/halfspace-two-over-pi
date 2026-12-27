import Half.SelCells

/-! # Averaging and rescaling a scalar minorant (Select §4.1)

All integrals run over positive frequencies. The weight is zero outside
the band. The scalar convention here evaluates (4) at y/2. -/

namespace Halfspace.Two.Sel
open Real Finset MeasureTheory
noncomputable section
variable {n : ℕ}

def weight (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then 2 * (1 - s + sin (2 * π * s) / (2 * π)) / sin (π * s) ^ 2
  else 0

def kernel (w : ℝ → ℝ) (T u : ℝ) := w (u / T) / T ^ 2

def Minorizes (w : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, IntegrableOn (fun s => w s * (1 - cos (π * s * y))) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, w s * (1 - cos (π * s * y))) ≤ |y|

lemma weighted_product (w : ℝ → ℝ) (a : Fin n → ℝ) (t s : ℝ) :
    w s * (1 - product a (s*t)) =
      Ex (fun x => w s * (1 - cos (π*s*(t*lin a x)))) := by
  rw [Ex_mul_left]
  have h := Ex_one_sub_cos a 0 (π * (s*t))
  simp only [mul_zero, cos_zero, one_mul, add_zero] at h
  rw [product, ← h]
  simp only [mul_assoc]

lemma averaged {w : ℝ → ℝ} (hw : Minorizes w) (a : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => w s * (1 - product a (s*t))) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi 0, w s * (1 - product a (s*t))) ≤ t * F a := by
  let f (x : Cube n) (s : ℝ) := w s * (1 - cos (π*s*(t*lin a x)))
  have hi (x : Cube n) (_ : x ∈ univ) : IntegrableOn (f x) (Set.Ioi 0) :=
    (hw (t*lin a x)).1
  have he : (fun s => w s * (1 - product a (s*t))) =
      fun s => (∑ x, f x s) / 2 ^ n := funext (weighted_product w a t)
  rw [he]
  refine ⟨(integrable_finsetSum _ hi).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hi, F, ← Ex_mul_left]
  apply Ex_mono
  intro x
  simpa only [abs_mul, abs_of_pos ht] using (hw (t*lin a x)).2

/-- One kernel at all frequencies, before subtracting the Gaussian reference. -/
theorem scaled {w : ℝ → ℝ} (hw : Minorizes w) (a : Fin n → ℝ)
    {T b : ℝ} (ht : 0 < T) (hb : 0 < b) :
    IntegrableOn (fun z => kernel w T (b*z) * (1 - product a z)) (Set.Ioi 0) ∧
      (∫ z in Set.Ioi 0, kernel w T (b*z) * (1 - product a z)) ≤ F a / b ^ 2 := by
  let f (s : ℝ) := w s * (1 - product a (s*(T/b)))
  have hbt := div_pos hb ht
  have he : (fun z => kernel w T (b*z) * (1 - product a z)) =
      fun z => f (z*(b/T)) / T ^ 2 := by
    funext z
    unfold f kernel
    rw [show z*(b/T)*(T/b) = z by field_simp, show b*z/T = z*(b/T) by ring]
    ring
  rw [he]
  obtain ⟨hi, hu⟩ := averaged hw a (div_pos ht hb)
  have h := integrableOn_Ioi_comp_mul_right_iff f 0 hbt
  rw [zero_mul] at h
  refine ⟨(h.mpr hi).div_const _, ?_⟩
  rw [integral_div, integral_comp_mul_right_Ioi f 0 hbt, zero_mul, smul_eq_mul]
  calc
    _ ≤ (b/T)⁻¹ * (T/b * F a) / T ^ 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp

def reference (b z : ℝ) := 2 / (π * b * z) ^ 2

def normal (z : ℝ) := exp (-(π ^ 2 / 2) * z ^ 2)

/-- First comparison in PROOF (4.1). The correction and the two moments
are integrated as whole terms, so no divergent integral is subtracted. -/
theorem comparison {w : ℝ → ℝ} (hw : Minorizes w) (a : Fin n → ℝ)
    {T b : ℝ} (ht : 0 < T) (hb : 0 < b)
    (hc : IntegrableOn (fun z => kernel w T (b*z) - reference b z) (Set.Ioi 0))
    (hc0 : (∫ z in Set.Ioi 0, kernel w T (b*z) - reference b z) = 0)
    (hg : IntegrableOn (fun z => reference b z * (1 - normal z)) (Set.Ioi 0))
    (hg0 : (∫ z in Set.Ioi 0, reference b z * (1 - normal z)) = √(2/π) / b^2) :
    (∫ z in Set.Ioi 0, reference b z * (normal z - product a z) -
      (kernel w T (b*z) - reference b z) * product a z) ≤ (F a - √(2/π)) / b^2 := by
  obtain ⟨hi, hu⟩ := scaled hw a ht hb
  have he : (fun z => reference b z * (normal z - product a z) -
      (kernel w T (b*z) - reference b z) * product a z) =
      fun z => kernel w T (b*z) * (1 - product a z) -
        (kernel w T (b*z) - reference b z) - reference b z * (1 - normal z) := by
    funext z
    ring
  have hd : IntegrableOn (fun z => kernel w T (b*z) * (1 - product a z) -
      (kernel w T (b*z) - reference b z)) (Set.Ioi 0) := hi.sub hc
  rw [he, integral_sub hd hg, integral_sub hi hc, hc0, sub_zero, hg0, sub_div]
  exact sub_le_sub hu le_rfl
end
end Halfspace.Two.Sel
