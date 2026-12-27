import Half.SelPrice

/-! # A fourth-order improvement to the central gain

Keep the cubic and quartic terms in the smaller, fourth-moment part of
the exponent only. This makes the untruncated gain at least 1/12 all
the way to β = 0.08. -/

namespace Halfspace.Two.Sel
open Real MeasureTheory
noncomputable section

lemma exp_fourth {x : ℝ} (hx : 0 ≤ x) :
    x-x^2/2+x^3/6-x^4/24 ≤ 1-exp (-x) := by
  let p := fun t : ℝ => 1-t+t^2/2-t^3/6+t^4/24
  have hp (t : ℝ) : HasDerivAt p (-1+t-t^2/2+t^3/6) t := by
    refine (((((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv ?_
    norm_num
    ring
  have h := le_of_deriv_nonneg (f := fun t => exp t * p t - 1)
    (f' := fun t => exp t * t^4/24) (b := x) (fun t => by
      refine (((hasDerivAt_exp t).mul (hp t)).sub_const 1).congr_deriv ?_
      unfold p
      ring) (by simp [p]) (fun _ _ _ => by positivity) x hx le_rfl
  have hh : exp (-x) ≤ p x := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos x), mul_comm]
    exact sub_nonneg.mp h
  unfold p at hh
  linarith

lemma exp_gain {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    v-v^2/2 + u^3/6-u^4/24 ≤ 1-exp (-v) := by
  let f := fun t : ℝ => 1-exp (-t)-t+t^2/2
  have hd (t : ℝ) : HasDerivAt f (exp (-t)-1+t) t := by
    refine (((((hasDerivAt_id' t).neg.exp).const_sub 1).sub (hasDerivAt_id' t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
    norm_num
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun t => (hd t).differentiableAt) (fun t => by
      rw [(hd t).deriv]; linarith [one_sub_le_exp_neg t])
  have hh := hm hv
  unfold f at hh
  linarith [exp_fourth hu]

def gain (β : ℝ) (f : ℕ → ℝ) := 1/6*f 2 + (2*β/45)*f 4 - (β/144)*f 6 -
  (β^2/270)*f 8 + (β^2/5184-β^3/2025)*f 10 - (β^3/248832)*f 14

def bell (k : ℕ) (z : ℝ) := (π*z)^k * normal z

def gainAt (β z : ℝ) := gain β (fun k => bell k z)

lemma gain_identity {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    let u := (π*z)^4*b^2/12
    let v := u+(π*z)^6*(b^2)^2/45
    gainAt (b^2) z = reference b z * (normal z * (v-v^2/2 + u^3/6-u^4/24)) := by
  dsimp only [gainAt, gain, bell, reference]
  field_simp
  ring

lemma gain_upper {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    gainAt (b^2) z ≤ 1/6*bell 2 z + (2*b^2/45)*bell 4 z := by
  let u := (π*z)^4*b^2/12
  let v := u+(π*z)^6*(b^2)^2/45
  have he : v-v^2/2 + u^3/6-u^4/24 ≤ v := by
    have hu : 0 ≤ u := by unfold u; positivity
    have hv : u ≤ v := by unfold v; exact le_add_of_nonneg_right (by positivity)
    linarith [exp_gain hu hv, one_sub_le_exp_neg v]
  rw [gain_identity hb hz]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (exp_pos _).le) (by unfold reference; positivity : 0 ≤ reference b z)).trans_eq ?_
  unfold v u reference bell normal
  field_simp
  ring

lemma gain_pointwise {n : ℕ} {a : Fin n → ℝ} (ha : dot a a = 1) {T b z : ℝ}
    (ht : 0 < T) (hb : 0 < b) (he : beta a = b^2) (hz : 0 < z)
    (hs : b*z/T ≤ 1/4) (hcentral : ∀ i, |π*z*a i| ≤ π/2) :
    gainAt (b^2) z ≤ kernel weight T (b*z) * (normal z - product a z) := by
  let u := (π*z)^4*b^2/12
  let v := u+(π*z)^6*(b^2)^2/45
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : u ≤ v := by unfold v; exact le_add_of_nonneg_right (by positivity)
  have hp : product a z ≤ normal z * exp (-v) := by
    refine (central ha hcentral).trans_eq ?_
    rw [he, normal, ← exp_add]
    unfold v u
    congr 1
    ring
  have hw : reference b z ≤ kernel weight T (b*z) := by
    rw [kernel, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (weight_lower (by positivity) hs)
    unfold reference
    field_simp
  have hn : 0 ≤ normal z := (exp_pos _).le
  have hq := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr (hu.trans hv))) hn
  rw [gain_identity hb hz]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_gain hu hv) hn)
    (by unfold reference; positivity : 0 ≤ reference b z)).trans ?_
  exact mul_le_mul hw (by linarith) (by linarith) (kernel_nonneg _ _)

end
end Halfspace.Two.Sel
