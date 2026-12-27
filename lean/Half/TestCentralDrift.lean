import Half.TestDriftPoint
import Half.TestCentralGain

/-! # Integrated drift with a freely chosen cubic projection -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
open MeasureTheory (volume)
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {a b c : ℝ}

def driftCost (k : Fin n → ℤ) (r c : ℝ) :=
  √(dot (cubicResidual k r) (cubicResidual k r))/(3 * mass k) +
    0.4 * √(∑ i, vec k i ^ 10) * √(mass k)/c^5

lemma central_drift (hd : 0 < mass k) (he : EvenForm k)
    (ho : dot (vec k) v = 0) (hv : dot v v = 1)
    (ha : 0 ≤ a) (hu : a ≤ π/2) (hb : ∀ i, a * |vec k i| ≤ 1.77)
    (hp : 0 < c) (hc : ∀ i, c^2 ≤ mass k-vec k i ^ 2) (r : ℝ) :
    √(mass k) * |∫ t in (0:ℝ)..a, driftIntegrand k v t| ≤ driftCost k r c * area := by
  let d := mass k
  let A := √(dot (cubicResidual k r) (cubicResidual k r))
  let B := √(∑ i, vec k i ^ 10)
  have hf : Continuous fun t : ℝ => A/3 * (t^2*bell (√d*t)) := by fun_prop
  have hg : Continuous fun t : ℝ => 2/15*B * (t^4*bell (c*t)) := by fun_prop
  have hi := (drift_inversion he v).integrable.mono_set
    (show Set.uIcc 0 a ⊆ Set.uIcc 0 (π/2) by
      rw [Set.uIcc_of_le ha,Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc le_rfl hu)
  have h := integral_mono_on ha hi.abs ((hf.add hg).intervalIntegrable _ _) (fun t ht =>
    drift_point hd ho hv ht.1 (ht.2.trans hu) (fun i => by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (hb i)) hc r)
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    integral_const_mul,integral_const_mul] at h
  have h₂ := scale_even_moment hd 1 0 a
  rw [mul_zero,pow_one,mul_one] at h₂
  have h₄ := scale_even_moment (show 0 < c^2 by positivity) 2 0 a
  rw [mul_zero,sqrt_sq hp.le,← pow_mul,← pow_succ] at h₄
  norm_num at h₄
  have ht := h₂.le.trans (moments (by positivity)).1
  have hs := h₄.le.trans (moments (by positivity)).2.1
  refine (mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs ha).trans h)
    (sqrt_nonneg _)).trans ?_
  change √d * _ ≤ (A/(3*d) + 0.4*B*√d/c^5)*area
  rw [mul_add,add_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div _ _ area,le_div_iff₀ (by unfold d; positivity)]
    unfold d
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ A from sqrt_nonneg _)]
  rw [div_mul_eq_mul_div _ _ area,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2/15*B*√d by unfold B; positivity)]

lemma projection_cost (k : Fin n → ℤ) {b R : ℝ}
    (hb : ∀ i, vec k i ^ 2 ≤ b) (hr : ∑ i, vec k i ^ 4 = R * mass k) :
    dot (cubicResidual k R) (cubicResidual k R) ≤ (R-1)*(b-R)*mass k := by
  have he (i : Fin n) :
      cubicResidual k R i ^ 2 ≤ (1+b-2*R)*vec k i ^ 4 + (R^2-b)*vec k i ^ 2 := by
    have h : 0 ≤ vec k i ^ 2 * (vec k i ^ 2 - 1) := by
      by_cases hi : k i = 0
      · simp [vec,hi]
      have hh : 1 ≤ |vec k i| := by unfold vec; exact_mod_cast Int.one_le_abs hi
      have hs := pow_le_pow_left₀ zero_le_one hh 2
      rw [sq_abs,one_pow] at hs
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs)
    unfold cubicResidual
    linarith only [mul_nonneg h (sub_nonneg.mpr (hb i))]
  rw [dot_self_eq]
  refine (sum_le_sum (s := univ) fun i _ => he i).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,hr,← dot_self_eq]
  unfold mass
  exact le_of_eq (by ring)

lemma tenth_cost (k : Fin n → ℤ) (hb : ∀ i, vec k i ^ 2 ≤ b) :
    ∑ i, vec k i ^ 10 ≤ b^3 * ∑ i, vec k i ^ 4 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (hb i) 3)
    (show 0 ≤ vec k i ^ 4 by positivity)
  linarith only [h]

end
end Halfspace.Two.Test
