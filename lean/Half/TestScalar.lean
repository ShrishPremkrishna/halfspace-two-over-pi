import Half.TestMinorant

/-! # Integer comparisons for the light test

The covariance errors, the two shifted-product upper bounds, and the
length and cancellation lower bounds all use the scale of the light
plan. The endpoints are rounded down independently in both coordinates.
-/
namespace Halfspace.Two.Test
open Real

structure Scalar where
  delta : ℤ
  eta : ℤ
  ordinary : ℤ
  inverse : ℤ
  length : ℤ
  cancel : ℤ

def endGuard (a : Scalar) (t y r s : ℤ) : Bool :=
  let A := 2*r*t - (1000000+r)*a.delta - (1000000-r)*a.eta
  decide (0 ≤ A ∧ 4000000*t*y ≤ a.length*A + 4*s*t*a.cancel)

def scalarGuard (p : LightPlan) (a : Scalar) : Bool :=
  decide (0 < p.t ∧ 0 ≤ a.delta ∧ a.delta ≤ 2*p.t ∧ 0 ≤ a.eta ∧
    0 < a.length ∧ 0 ≤ a.cancel ∧
    9412*p.y ≤ 11350*p.z-10000*a.ordinary-1350*a.inverse) &&
  endGuard a p.t p.y 788424 615132 && endGuard a p.t p.y 900000 435889

private lemma endpoint {t y r s d e L z ρ : ℝ} (ht : 0 < t)
    (hd : d ≤ 2*t) (he : 0 ≤ e) (hL : 0 < L) (hz : 0 ≤ z)
    (hr : r/1000000 ≤ ρ) (hs : s/1000000 ≤ sine ρ)
    (ha : 0 ≤ 2*r*t - (1000000+r)*d - (1000000-r)*e)
    (hb : 4000000*t*y ≤ L*(2*r*t - (1000000+r)*d - (1000000-r)*e) + 4*s*t*z) :
    0 ≤ tiltCoeff (d/t) (e/t) ρ ∧
    y/t ≤ L/t/2 * tiltCoeff (d/t) (e/t) ρ + sine ρ * (z/t) := by
  have hm : tiltCoeff (d/t) (e/t) (r/1000000) ≤ tiltCoeff (d/t) (e/t) ρ := by
    unfold tiltCoeff
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2*t-d+e by linarith)]
  constructor
  · refine le_trans ?_ hm
    unfold tiltCoeff
    field_simp
    linarith only [ha]
  · refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L/t/2))
      (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ z/t)))
    unfold tiltCoeff
    field_simp
    linarith only [hb]

private lemma rounded_left : 788424/1000000 ≤ leftEnd ∧ 615132/1000000 ≤ sine leftEnd := by
  have h : leftEnd^2 = 1.115^2/2 := by
    rw [leftEnd, div_pow, sq_sqrt (by norm_num)]
  constructor
  · apply le_of_sq_le_sq _ left_pos.le
    rw [h]; norm_num
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [h, sq_sqrt (by norm_num)]
    norm_num

private lemma rounded_right : 900000/1000000 ≤ rightEnd ∧ 435889/1000000 ≤ sine rightEnd := by
  constructor
  · norm_num [rightEnd]
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [rightEnd, sq_sqrt (by norm_num)]
    norm_num

theorem scalar_valid {p : LightPlan} {a : Scalar} (h : scalarGuard p a = true) :
    Comparisons (p.z/(p.t:ℝ)) (p.y/(p.t:ℝ)) (a.delta/(p.t:ℝ)) (a.eta/(p.t:ℝ))
      (a.ordinary/(p.t:ℝ)) (a.inverse/(p.t:ℝ)) (a.length/(p.t:ℝ)) (a.cancel/(p.t:ℝ)) := by
  simp only [scalarGuard, endGuard, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht,hd,hd',he,hL,hz,hi⟩,hl⟩,hr⟩ := h
  have ht' : 0 < (p.t : ℝ) := by exact_mod_cast ht
  have h₁ := endpoint (y := p.y) (d := a.delta) (e := a.eta) (L := a.length) (z := a.cancel)
    ht' (by exact_mod_cast hd') (by exact_mod_cast he) (by positivity) (by positivity)
    rounded_left.1 rounded_left.2 (by exact_mod_cast hl.1) (by exact_mod_cast hl.2)
  have h₂ := endpoint (y := p.y) (d := a.delta) (e := a.eta) (L := a.length) (z := a.cancel)
    ht' (by exact_mod_cast hd') (by exact_mod_cast he) (by positivity) (by positivity)
    rounded_right.1 rounded_right.2 (by exact_mod_cast hr.1) (by exact_mod_cast hr.2)
  refine ⟨by positivity, by positivity, by positivity, ?_, h₁.1, h₂.1, h₁.2, h₂.2⟩
  have hi' : 9412*(p.y:ℝ) ≤ 11350*p.z-10000*a.ordinary-1350*a.inverse := by exact_mod_cast hi
  field_simp
  linarith only [hi']

end Halfspace.Two.Test
