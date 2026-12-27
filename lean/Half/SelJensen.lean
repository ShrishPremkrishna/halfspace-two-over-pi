import Half.SelLogCos

/-! # Projecting the correction to the Gaussian onto an integer change of cell -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a e : Fin n → ℝ} {k : Fin n → ℤ} {z : ℝ}

lemma project_log (he : ∀ i, |e i| < 1/2) (hm : 0 < mass k) :
    |dot e (vec k) / mass k| < 1/2 ∧
    ∑ i, logFactor (e i) ≤ mass k * logFactor (dot e (vec k) / mass k) := by
  let w := fun i => vec k i^2 / mass k
  let t := fun i => e i / vec k i
  have hw (i) (_ : i ∈ univ) : 0 ≤ w i := div_nonneg (sq_nonneg _) hm.le
  have hw' : ∑ i, w i = 1 := by
    unfold w
    rw [← sum_div, ← dot_self_eq, ← mass, div_self hm.ne']
  have ht (i) (_ : i ∈ univ) : t i ∈ Set.Ioo (-1/2:ℝ) (1/2) := by
    have h : |t i| < 1/2 := by
      by_cases h₀ : k i = 0
      · simp [t, vec, h₀]
      have hh : (1:ℝ) ≤ |vec k i| := by
        rw [vec]
        exact_mod_cast (show (1:ℤ) ≤ |k i| by
          rcases lt_or_gt_of_ne h₀ with h|h <;> simp [abs_of_neg, abs_of_pos, h] <;> omega)
      rw [show t i = _ from rfl, abs_div]
      exact (div_le_self (abs_nonneg _) hh).trans_lt (he i)
    exact ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2⟩
  have hmean : ∑ i, w i • t i = dot e (vec k)/mass k := by
    rw [dot, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [w, t, smul_eq_mul]
    by_cases hz : vec k i = 0
    · simp [hz]
    field_simp
  have hj := logFactor_concave.le_map_sum hw hw' ht
  have hmem := logFactor_concave.1.sum_mem hw hw' ht
  rw [hmean] at hj hmem
  refine ⟨abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj hm.le)
  rw [mul_sum]
  refine sum_le_sum fun i _ => (logFactor_scale (he i) (k i)).trans_eq ?_
  simp only [w, t, vec, smul_eq_mul]
  field_simp

def miss (a : Fin n → ℝ) (z : ℝ) := z • a - vec (nearest a z)

lemma miss_cos (a : Fin n → ℝ) (z : ℝ) (i : Fin n) :
    cos (π*miss a z i) = |cos (π*z*a i)| := by
  rw [abs_cos_dpi, dpi_eq, ← cos_abs (π*miss a z i), abs_mul, abs_of_pos pi_pos]
  rfl

lemma miss_strict (hp : 0 < product a z) (i : Fin n) : |miss a z i| < 1/2 := by
  have h : |miss a z i| ≤ 1/2 := nearest_error a z i
  refine h.lt_of_ne fun he => ?_
  have hh := miss_cos a z i
  rw [← cos_abs, abs_mul, abs_of_pos pi_pos, he, mul_one_div, cos_pi_div_two] at hh
  exact (prod_ne_zero_iff.mp (show ∏ j, cos (π*z*a j) ≠ 0 from hp.ne') i (mem_univ _))
    (abs_eq_zero.mp hh.symm)

lemma product_eq (hp : 0 < product a z) :
    product a z = exp (-(π^2/2)*distSq a z + ∑ i, logFactor (miss a z i)) := by
  have he : ∑ i, logFactor (miss a z i) =
      (∑ i, log (cos (π*miss a z i))) + π^2/2*distSq a z := by
    unfold logFactor
    rw [sum_add_distrib, distSq, dot_self_eq, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by unfold miss; ring
  rw [he, neg_mul, ← add_assoc, neg_add_cancel_comm, exp_sum]
  conv_lhs => rw [← abs_of_pos hp, product, abs_prod]
  exact prod_congr rfl fun i _ => by rw [exp_log (half_cos_pos (miss_strict hp i)), miss_cos]

theorem project_product (hp : 0 < product a z) (hm : 0 < mass k) :
    |dot (miss a z) (vec k)/mass k| < 1/2 ∧
    product a z ≤ exp (-(π^2/2)*distSq a z +
      mass k * logFactor (dot (miss a z) (vec k)/mass k)) := by
  have h := project_log (miss_strict hp) hm
  exact ⟨h.1, (product_eq hp).trans_le (exp_le_exp.mpr (add_le_add le_rfl h.2))⟩

end
end Halfspace.Two.Sel
