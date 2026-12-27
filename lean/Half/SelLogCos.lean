import Half.SelProjection

/-! # Log concavity after removing the Gaussian

For integer projections we also need the scaling inequality at divisors
of size at least one. Both facts follow from monotonicity of secant squared. -/

namespace Halfspace.Two.Sel
open Real
noncomputable section

def logFactor (x : ℝ) := log (cos (π*x)) + (π*x)^2/2

lemma half_cos_pos {x : ℝ} (hx : |x| < 1/2) : 0 < cos (π*x) := by
  apply cos_pos_of_mem_Ioo
  obtain ⟨l,r⟩ := abs_lt.mp hx
  constructor <;> nlinarith [pi_pos]

lemma logFactor_deriv {x : ℝ} (hx : |x| < 1/2) :
    HasDerivAt logFactor (π*(π*x-tan (π*x))) x := by
  have h := (hasDerivAt_id' x).const_mul π
  refine ((h.cos.log (half_cos_pos hx).ne').add ((h.pow 2).div_const 2)).congr_deriv ?_
  rw [tan_eq_sin_div_cos]
  norm_num
  ring

lemma logFactor_concave : ConcaveOn ℝ (Set.Ioo (-1/2) (1/2)) logFactor := by
  have h (x : ℝ) (hx : x ∈ Set.Ioo (-1/2:ℝ) (1/2)) : |x| < 1/2 :=
    abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioo _ _)
    (f' := fun x => π*(π*x-tan (π*x))) (f'' := fun x => π^2*(1-1/cos (π*x)^2))
    (fun x hx => (logFactor_deriv (h x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (logFactor_deriv (h x (interior_subset hx))).hasDerivWithinAt) ?_ ?_
  · intro x hx
    have hp := half_cos_pos (h x (interior_subset hx))
    have hg := (hasDerivAt_id' x).const_mul π
    apply HasDerivAt.hasDerivWithinAt
    refine ((hg.sub ((hasDerivAt_tan hp.ne').comp x hg)).const_mul π).congr_deriv ?_
    ring
  · intro x hx
    have hp := half_cos_pos (h x (interior_subset hx))
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    nlinarith [cos_le_one (π*x)]

lemma increasing_zero {f f' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hd : ∀ t ∈ Set.Icc 0 u, HasDerivAt f (f' t) t)
    (hn : ∀ t ∈ Set.Icc 0 u, 0 ≤ f' t) : f 0 ≤ f u := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hn x (interior_subset hx))
  exact hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu

lemma tan_scale {x c : ℝ} (hx : 0 ≤ x) (hu : x < π/2) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    tan (c*x) ≤ c*tan x := by
  have hp (t : ℝ) (ht : t ∈ Set.Icc 0 x) : 0 < cos t := by
    apply cos_pos_of_mem_Ioo
    exact ⟨by linarith [ht.1, pi_pos], ht.2.trans_lt hu⟩
  have hq (t : ℝ) (ht : t ∈ Set.Icc 0 x) : 0 < cos (c*t) :=
    hp _ ⟨mul_nonneg hc ht.1, (mul_le_of_le_one_left ht.1 hc').trans ht.2⟩
  have hh := increasing_zero (f := fun t => c*tan t-tan (c*t))
    (f' := fun t => c/cos t^2-c/cos (c*t)^2) hx (fun t ht => by
      refine (((hasDerivAt_tan (hp t ht).ne').const_mul c).sub
        ((hasDerivAt_tan (hq t ht).ne').comp t ((hasDerivAt_id' t).const_mul c))).congr_deriv ?_
      ring) (fun t ht => by
        have hp' := hp t ht
        refine sub_nonneg.mpr (div_le_div_of_nonneg_left hc (by positivity) ?_)
        exact pow_le_pow_left₀ hp'.le (cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hc ht.1)
          (by linarith [ht.2, pi_pos]) (mul_le_of_le_one_left ht.1 hc')) 2)
  simpa [sub_nonneg] using hh

lemma log_cos_scale {x c : ℝ} (hx : 0 ≤ x) (hu : x < π/2) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c^2 * log (cos x) ≤ log (cos (c*x)) := by
  have hh := increasing_zero (f := fun t => log (cos (c*t))-c^2*log (cos t))
    (f' := fun t => c*(c*tan t-tan (c*t))) hx (fun t ht => by
      have hp : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos], ht.2.trans_lt hu⟩
      have hq : 0 < cos (c*t) := cos_pos_of_mem_Ioo
        ⟨by linarith [mul_nonneg hc ht.1,pi_pos], (mul_le_of_le_one_left ht.1 hc').trans_lt
          (ht.2.trans_lt hu)⟩
      refine ((((hasDerivAt_id' t).const_mul c).cos.log hq.ne').sub
        (((hasDerivAt_cos t).log hp.ne').const_mul (c^2))).congr_deriv ?_
      rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
      ring) (fun _ ht => mul_nonneg hc (sub_nonneg.mpr (tan_scale ht.1 (ht.2.trans_lt hu) hc hc')))
  simpa [sub_nonneg] using hh

lemma logFactor_quartic {x : ℝ} (hx : |x| < 1/2) : logFactor x ≤ -(π*x)^4/12 := by
  have h := cos_le_quartic' (y := π*x) (by
    rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos])
  rw [← log_le_iff_le_exp (half_cos_pos hx)] at h
  unfold logFactor
  linarith

lemma logFactor_scale {x : ℝ} (hx : |x| < 1/2) (j : ℤ) :
    logFactor x ≤ (j:ℝ)^2 * logFactor (x/j) := by
  by_cases hj : j = 0
  · have hh := logFactor_quartic hx
    rw [hj, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    linarith [show 0 ≤ (π*x)^4 by positivity]
  have hd : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| by
    rcases lt_or_gt_of_ne hj with h|h <;> simp [abs_of_neg, abs_of_pos, h] <;> omega)
  have hp : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have h := log_cos_scale (x := |π*x|) (c := 1/|(j:ℝ)|) (abs_nonneg _)
    (by rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos]) (by positivity)
    ((div_le_one (by positivity)).mpr hd)
  rw [one_div, inv_pow, sq_abs, inv_mul_eq_div, inv_mul_eq_div, ← abs_div, cos_abs, cos_abs,
    show π*x/j = π*(x/j) by ring, div_le_iff₀ (by positivity), mul_comm _ ((j:ℝ)^2)] at h
  unfold logFactor
  rw [mul_add]
  refine add_le_add h (le_of_eq ?_)
  field_simp

end
end Halfspace.Two.Sel
