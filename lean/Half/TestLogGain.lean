import Half.TestUniform

/-! # The central log ratio against a flat block

Subtract the cubic part of the tangent before comparing at the two
arguments. The remaining derivative has the sign of a difference
of tan² x − x², which increases up to the first pole.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section

private lemma increasing {f g : ℝ → ℝ} {b : ℝ}
    (hd : ∀ x, 0 ≤ x → x ≤ b → HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → x ≤ b → 0 ≤ g x) : MonotoneOn f (Set.Icc 0 b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
  · exact fun x h => (hd x h.1 h.2).continuousAt.continuousWithinAt
  · exact fun x h => (hd x (interior_subset h).1 (interior_subset h).2).hasDerivWithinAt
  exact fun x h => hg x (interior_subset h).1 (interior_subset h).2

private lemma cos_pos157 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1.57) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_gt_d6]⟩

private lemma tan_deriv157 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1.57) :
    HasDerivAt tan (1+tan t^2) t := by
  have hc := (cos_pos157 ht hu).ne'
  convert hasDerivAt_tan hc using 1
  rw [one_div,← inv_one_add_tan_sq hc,inv_inv]

lemma tan_gap_mono : MonotoneOn (fun t => tan t^2-t^2) (Set.Icc 0 1.57) := by
  apply increasing (g := fun t => 2*tan t*(1+tan t^2)-2*t)
  · intro x hx hu
    convert ((tan_deriv157 hx hu).pow 2).sub (hasDerivAt_pow 2 x) using 1
    norm_num
  intro x hx hu
  have ht : x ≤ tan x := by
    rw [tan_eq_sin_div_cos,le_div_iff₀ (cos_pos157 hx hu)]
    have h := tan_quartic hx (by linarith [pi_gt_d6])
    linarith only [h,mul_nonneg (cos_pos157 hx hu).le (pow_nonneg hx 3)]
  linarith only [ht,pow_nonneg (hx.trans ht) 3]

lemma scaled_tangent {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) (hu : a*t ≤ 1.57) :
    a*tan t + (a^3-a)*t^3/3 ≤ tan (a*t) := by
  have hap : 0 < a := by linarith
  have hc {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ t) : x ≤ a*x ∧ a*x ≤ 1.57 :=
    ⟨le_mul_of_one_le_left hx ha,(mul_le_mul_of_nonneg_left hy hap.le).trans hu⟩
  have hm : MonotoneOn (fun x => tan (a*x) - a*tan x - (a^3-a)*x^3/3) (Set.Icc 0 t) := by
    apply increasing (g := fun x => a*((tan (a*x)^2-(a*x)^2) - (tan x^2-x^2)))
    · intro x hx hy
      obtain ⟨h₁,h₂⟩ := hc hx hy
      convert (((tan_deriv157 (hx.trans h₁) h₂).comp x ((hasDerivAt_id' x).const_mul a)).sub
        ((tan_deriv157 hx (h₁.trans h₂)).const_mul a)).sub
        ((((hasDerivAt_id' x).pow 3).const_mul (a^3-a)).div_const 3) using 1
      · rfl
      norm_num
      ring
    intro x hx hy
    obtain ⟨h₁,h₂⟩ := hc hx hy
    exact mul_nonneg hap.le (sub_nonneg.mpr
      (tan_gap_mono ⟨hx,h₁.trans h₂⟩ ⟨hx.trans h₁,h₂⟩ h₁))
  have he := hm ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  simp at he
  linarith only [he]

private lemma log_deriv157 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1.57) :
    HasDerivAt (fun x => log (cos x)) (-tan t) t := by
  simpa only [tan_eq_sin_div_cos,neg_div] using
    (hasDerivAt_cos t).log (cos_pos157 ht hu).ne'

lemma scaled_log {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) (hu : a*t ≤ 1.57) :
    log (cos (a*t)) ≤ a^2*log (cos t) - (a^4-a^2)*t^4/12 := by
  have hap : 0 < a := by linarith
  have hm : MonotoneOn (fun x => a^2*log (cos x) - (a^4-a^2)*x^4/12 - log (cos (a*x)))
      (Set.Icc 0 t) := by
    apply increasing (g := fun x => a*(tan (a*x) - (a*tan x + (a^3-a)*x^3/3)))
    · intro x hx hy
      have h₁ := le_mul_of_one_le_left hx ha
      have h₂ := (mul_le_mul_of_nonneg_left hy hap.le).trans hu
      convert (((log_deriv157 hx (h₁.trans h₂)).const_mul (a^2)).sub
        ((((hasDerivAt_id' x).pow 4).const_mul (a^4-a^2)).div_const 12)).sub
        ((log_deriv157 (hx.trans h₁) h₂).comp x ((hasDerivAt_id' x).const_mul a)) using 1
      · rfl
      norm_num
      ring
    exact fun x hx hy => mul_nonneg hap.le (sub_nonneg.mpr
      (scaled_tangent ha hx ((mul_le_mul_of_nonneg_left hy hap.le).trans hu)))
  have he := hm ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  simpa using he

variable {n : ℕ} {k : Fin n → ℤ} {t L : ℝ}

lemma log_ratio (ht : 0 ≤ t) (hu : t ≤ 1.57) (hb : ∀ i, t*|vec k i| ≤ 1.57)
    (hl : L ≤ (∑ i, vec k i ^ 4) - mass k) :
    phi (t • vec k) ≤ |cos t|^(mass k) * exp (-(L*t^4/12)) := by
  have hc (i : Fin n) : 0 < cos (t*vec k i) := by
    rw [← cos_abs,abs_mul,abs_of_nonneg ht]
    exact cos_pos157 (by positivity) (hb i)
  have hi (i : Fin n) : log (cos (t*vec k i)) ≤
      vec k i ^ 2 * log (cos t) - (vec k i ^ 4-vec k i ^ 2)*t^4/12 := by
    by_cases h : k i = 0
    · simp [vec,h]
    have ha : 1 ≤ |vec k i| := by unfold vec; exact_mod_cast Int.one_le_abs h
    have he := scaled_log ha ht (by rw [mul_comm]; exact hb i)
    rw [sq_abs,Even.pow_abs (by decide : Even (4:ℕ)),mul_comm _ t] at he
    rw [← cos_abs (t*vec k i),abs_mul,abs_of_nonneg ht]
    exact he
  have hsum := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_sub_distrib,← sum_mul,← sum_div,← sum_mul,sum_sub_distrib,
    ← dot_self_eq,← show mass k = dot (vec k) (vec k) from rfl] at hsum
  have hp : 0 < ∏ i, cos (t*vec k i) := prod_pos fun i _ => hc i
  change (∏ i, cos (t*vec k i)) ≤ _
  rw [← exp_log hp,log_prod (fun i _ => (hc i).ne'),abs_of_pos (cos_pos157 ht hu),
    Real.rpow_def_of_pos (cos_pos157 ht hu),← exp_add,exp_le_exp]
  linarith only [hsum,mul_le_mul_of_nonneg_right hl (show 0 ≤ t^4 by positivity)]

lemma exp_defect {w : ℝ} (hw : 0 ≤ w) : w-w^2/2 ≤ 1-exp (-w) := by
  have h := le_of_deriv_nonneg (f := fun x => 1-exp (-x)-(x-x^2/2))
    (f' := fun x => exp (-x) - (1-x)) (b := w)
    (fun x => by
      convert (((hasDerivAt_id' x).neg.exp).const_sub 1).sub
        ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)) using 1
      simp only [Pi.neg_apply]
      ring)
    (by norm_num) (fun x _ _ => by linarith only [add_one_le_exp (-x)]) w hw le_rfl
  exact sub_nonneg.mp h

lemma flat_gaussian {d : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : t ≤ π/2) :
    |cos t|^d ≤ bell (√d*t) := by
  have h := cos_le_quartic' (show |t| ≤ π/2 by rwa [abs_of_nonneg ht])
  rw [abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hu)]
  refine (rpow_le_rpow (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hu) h hd).trans ?_
  rw [← exp_mul,bell,mul_pow,sq_sqrt hd,exp_le_exp]
  linarith only [mul_nonneg hd (show 0 ≤ t^4 by positivity)]

lemma point_gain (ht : 0 < t) (hu : t ≤ 1.57) (hb : ∀ i, t*|vec k i| ≤ 1.57)
    (hp : 0 ≤ L) (hl : L ≤ (∑ i, vec k i ^ 4) - mass k) :
    L/12*(t^2*|cos t|^(mass k)) - L^2/288*(t^6*bell (√(mass k)*t)) ≤
      gainIntegrand k t := by
  let w := L*t^4/12
  have he := log_ratio ht.le hu hb hl
  have hw : 0 ≤ w := by unfold w; positivity
  have hx : |cos t|^(mass k) * (w-w^2/2) ≤ |cos t|^(mass k)-phi (t • vec k) := by
    linarith only [he,mul_le_mul_of_nonneg_left (exp_defect hw)
      (show 0 ≤ |cos t|^(mass k) by positivity)]
  have hn : 0 ≤ |cos t|^(mass k)-phi (t • vec k) := sub_nonneg.mpr
    (he.trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr hw))))
  have hs := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_gt_three])
  refine le_trans ?_ (div_le_div_of_nonneg_left hn (by positivity : 0 < sin t ^ 2)
    (pow_le_pow_left₀ hs.le (sin_le ht.le) 2))
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hx
  have hf := flat_gaussian (show 0 ≤ mass k from dot_self_nonneg _) ht.le
    (by linarith [pi_gt_d6])
  unfold w
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ L^2*t^8 by positivity)]

end
end Halfspace.Two.Test
