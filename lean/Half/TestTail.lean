import Half.TestGauss

/-! # A finite Gaussian tail bound by a single antiderivative -/
namespace Halfspace.Two.Test
open Real MeasureTheory intervalIntegral
noncomputable section

def cost (c x : ℝ) := (2+x^2)*exp (-(c*x^2)/2)
def tail (c a : ℝ) := (a/c+(2+1/c)/(a*c))*exp (-(c*a^2)/2)

@[fun_prop] lemma cost_cont (c : ℝ) : Continuous (cost c) := by unfold cost; fun_prop

lemma tail_le {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ b) :
    (∫ x in a..b, cost c x) ≤ tail c a := by
  let u := (2+1/c)/(a*c)
  have hu : 0 ≤ u := by unfold u; positivity
  have he : u*(a*c) = 2+1/c := div_mul_cancel₀ _ (by positivity)
  let f := fun x : ℝ => -((x/c+u)*exp (-(c*x^2)/2))
  let g := fun x : ℝ => (x^2+u*(x*c)-1/c)*exp (-(c*x^2)/2)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    unfold f g
    convert ((((hasDerivAt_id' x).div_const c).add_const u).mul
      ((((hasDerivAt_id' x).pow 2).const_mul c).neg.div_const 2).exp).neg using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    field_simp
    ring
  have hg : IntervalIntegrable g volume a b :=
    (by unfold g; fun_prop : Continuous g).intervalIntegrable _ _
  refine (integral_mono_on hb ((cost_cont c).intervalIntegrable _ _) hg ?_).trans ?_
  · intro x hx
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith only [he,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx.1 hc.le) hu]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hg]
  have h : f b ≤ 0 := by
    have := ha.trans_le hb
    unfold f
    exact neg_nonpos.mpr (by positivity)
  change f b - -((a/c+u)*exp (-(c*a^2)/2)) ≤ (a/c+u)*exp (-(c*a^2)/2)
  linarith only [h]

lemma tail_bound {f : ℝ → ℝ} {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ b)
    (hf : Continuous f) (h : ∀ x ∈ Set.Icc a b, f x ≤ cost c x) :
    (∫ x in a..b, f x) ≤ tail c a :=
  (integral_mono_on hb (hf.intervalIntegrable _ _) ((cost_cont c).intervalIntegrable _ _) h).trans
    (tail_le hc ha hb)

end
end Halfspace.Two.Test
