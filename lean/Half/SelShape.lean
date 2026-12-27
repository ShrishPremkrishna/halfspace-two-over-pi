import Half.SelBand

/-! # Sign of the derivative of the scaled band weight -/

namespace Halfspace.Two.Sel
open Real
noncomputable section

def shape (x : ℝ) := (π-2*x)*sin x + cos x*(sin x^2-x*(π-x))
def bend (x : ℝ) := x*(π-x) - 3*sin x^2
def slopeTerm (x : ℝ) := π-2*x-3*sin (2*x)

lemma shape_deriv (x : ℝ) : HasDerivAt shape (sin x * bend x) x := by
  have h := hasDerivAt_id' x
  refine ((((h.const_mul 2).const_sub π).mul (hasDerivAt_sin x)).add
    ((hasDerivAt_cos x).mul (((hasDerivAt_sin x).pow 2).sub
      (h.mul (h.const_sub π))))).congr_deriv ?_
  simp [bend, Pi.mul_apply]
  linear_combination 2*sin x*sin_sq_add_cos_sq x

lemma bend_deriv (x : ℝ) : HasDerivAt bend (slopeTerm x) x := by
  have h := hasDerivAt_id' x
  refine ((h.mul (h.const_sub π)).sub (((hasDerivAt_sin x).pow 2).const_mul 3)).congr_deriv ?_
  simp [slopeTerm, sin_two_mul]
  ring

lemma slopeTerm_cross {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π/2)
    (h : slopeTerm a < 0) : slopeTerm b ≤ 0 := by
  let t := (π-2*b)/(π-2*a)
  have hd : 0 < π-2*a := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have hu : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : t*(π-2*a) = π-2*b := div_mul_cancel₀ _ hd.ne'
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show 2*a ∈ Set.Icc 0 π from ⟨by linarith, by linarith⟩)
    (show π ∈ Set.Icc 0 π from ⟨pi_pos.le, le_rfl⟩)
    ht (sub_nonneg.mpr hu) (by ring)
  simp only [smul_eq_mul, sin_pi, mul_zero, add_zero,
    show t*(2*a)+(1-t)*π = 2*b by linarith] at hc
  unfold slopeTerm at *
  linarith only [mul_nonpos_of_nonneg_of_nonpos ht h.le, hc, he]

lemma bend_cross {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < π/2)
    (h : bend u < 0) : bend v ≤ 0 := by
  have hc : Continuous bend := by unfold bend; fun_prop
  obtain ⟨a, ha, he⟩ := exists_hasDerivAt_eq_slope bend slopeTerm hu hc.continuousOn (fun x _ => bend_deriv x)
  obtain ⟨b, hb, hf⟩ := exists_hasDerivAt_eq_slope bend slopeTerm huv hc.continuousOn (fun x _ => bend_deriv x)
  have hn : slopeTerm a < 0 := by
    rw [he, show bend 0 = 0 by simp [bend], sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos h hu
  have hm := slopeTerm_cross ha.1 (ha.2.trans hb.1) (hb.2.trans hv) hn
  rw [hf, div_nonpos_iff] at hm
  rcases hm with h'|h' <;> linarith [h'.1, h'.2]

lemma shape_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ π/2) : 0 ≤ shape x := by
  have h₁ : shape (π/2) = 0 := by simp [shape]; ring
  rcases hu.eq_or_lt with rfl|hh
  · exact h₁.ge
  by_contra! hn
  have hc : Continuous shape := by unfold shape; fun_prop
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope shape (fun t => sin t*bend t) hx
    hc.continuousOn (fun t _ => shape_deriv t)
  obtain ⟨v, hv, hf⟩ := exists_hasDerivAt_eq_slope shape (fun t => sin t*bend t) hh
    hc.continuousOn (fun t _ => shape_deriv t)
  have hp := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])
  have hq := sin_pos_of_pos_of_lt_pi (hx.trans hv.1) (by linarith [hv.2, pi_pos])
  rw [show shape 0 = 0 by simp [shape], sub_zero, sub_zero] at he
  have hneg : bend u < 0 :=
    neg_of_mul_neg_right (he.trans_lt (div_neg_of_neg_of_pos hn hx)) hp.le
  have hnon := bend_cross hu.1 (hu.2.trans hv.1) hv.2 hneg
  have hh' := mul_nonpos_of_nonneg_of_nonpos hq.le hnon
  rw [hf, h₁] at hh'
  exact (not_lt_of_ge hh') (div_pos (by linarith) (by linarith))

lemma shape_reflect (x : ℝ) : shape (π-x) = -shape x := by
  rw [shape, shape, sin_pi_sub, cos_pi_sub]
  ring

end
end Halfspace.Two.Sel
