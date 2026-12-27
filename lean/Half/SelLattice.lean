import Half.SelMoments
import Half.SelFar

/-! # Integrating the one-coordinate Gaussian on nonzero cells

Extend a quadratic upper bound for the inverse square across the real
line. Its odd part integrates to zero. The even parts cost ζ(2) and ζ(4). -/

namespace Halfspace.Two.Sel
open Real MeasureTheory
noncomputable section

def cover (τ d x : ℝ) := d^2 * monomial τ 0 x - 2*d^3 * monomial τ 1 x +
    8*d^4 * monomial τ 2 x

lemma cover_eq (τ d x : ℝ) :
    cover τ d x = d^2 * (1-2*(d*x)+8*(d*x)^2) * exp (-τ*x^2) := by
  unfold cover monomial
  ring

lemma cover_nonneg (τ d x : ℝ) : 0 ≤ cover τ d x := by
  rw [cover_eq]
  have : 0 ≤ 1-2*(d*x)+8*(d*x)^2 := by nlinarith [sq_nonneg (1-d*x), sq_nonneg (d*x)]
  positivity

lemma cover_integrable {τ : ℝ} (ht : 0 < τ) (d : ℝ) : Integrable (cover τ d) :=
  (((monomial_int ht 0).const_mul _).sub ((monomial_int ht 1).const_mul _)).add
    ((monomial_int ht 2).const_mul _)

lemma cover_integral {τ : ℝ} (ht : 0 < τ) (d : ℝ) :
    (∫ x, cover τ d x) = √(π/τ)*d^2 + (4*√(π/τ)/τ)*d^4 := by
  unfold cover
  have hi := (monomial_int ht 0).const_mul (d^2)
  have hj := (monomial_int ht 1).const_mul (2*d^3)
  rw [integral_add (hi.sub' hj) ((monomial_int ht 2).const_mul _), integral_sub hi hj,
    integral_const_mul, integral_const_mul, integral_const_mul, moment_zero,
    moment_one ht, moment_two ht]
  ring

lemma inv_sq_quadratic {t : ℝ} (ht : -1/2 ≤ t) :
    1 ≤ (1+t)^2 * (1-2*t+8*t^2) := by
  have h := mul_nonneg (sq_nonneg t) (mul_nonneg (by linarith : 0 ≤ 1+2*t)
    (by linarith : 0 ≤ 5+4*t))
  linarith

def lattice (τ u z : ℝ) := exp (-τ * offset u z ^ 2) / z^2

lemma lattice_cover {u z : ℝ} (hu : 0 < u) (hz : 0 < z) (τ : ℝ)
    {j : ℕ} (hj : 0 < j) (he : round (z*u) = (j:ℤ)) :
    lattice τ u z ≤ cover τ (u/j) (z-j/u) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h := (abs_le.mp (abs_sub_round (z*u))).1
  rw [he, Int.cast_natCast] at h
  have ht : -1/2 ≤ u/j*(z-j/u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_sub, mul_div_cancel₀ _ hu.ne']
    linarith
  have hi := inv_sq_quadratic ht
  rw [show 1+u/j*(z-j/u) = z*(u/j) by field_simp; ring, mul_pow] at hi
  rw [lattice, offset, he, Int.cast_natCast, cover_eq, div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hi (exp_pos (-τ*(z-j/u)^2)).le using 1 <;> ring

lemma translate_integrable {f : ℝ → ℝ} (hi : Integrable f) (r : ℝ) :
    Integrable (fun z => f (z-r)) := by
  have hh := (measurePreserving_add_right (volume : Measure ℝ) (-r)).integrable_comp_of_integrable hi
  simpa only [Function.comp_def, sub_eq_add_neg] using hh

lemma lattice_cell {τ u : ℝ} (ht : 0 < τ) (hu : 0 < u) {j : ℕ} (hj : 0 < j)
    {E : Set ℝ} (hm : MeasurableSet E) (hz : ∀ z ∈ E, 0 < z)
    (he : ∀ z ∈ E, round (z*u) = (j:ℤ)) (hi : IntegrableOn (lattice τ u) E) :
    (∫ z in E, lattice τ u z) ≤ √(π/τ)*u^2*(1/(j:ℝ)^2) +
        (4*√(π/τ)/τ)*u^4*(1/(j:ℝ)^4) := by
  have hg : Integrable (fun z => cover τ (u/j) (z-j/u)) :=
    translate_integrable (cover_integrable ht (u/j)) (j/u)
  calc
    _ ≤ ∫ z in E, cover τ (u/j) (z-j/u) :=
      setIntegral_mono_on hi hg.integrableOn hm fun z hz' => lattice_cover hu (hz z hz') τ hj (he z hz')
    _ ≤ ∫ z, cover τ (u/j) (z-j/u) :=
      setIntegral_le_integral hg (Filter.Eventually.of_forall fun _ => cover_nonneg _ _ _)
    _ = _ := by
      rw [integral_sub_right_eq_self, cover_integral ht, div_pow, div_pow]
      ring

end
end Halfspace.Two.Sel
