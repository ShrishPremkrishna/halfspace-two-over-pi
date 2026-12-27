import Half.SelFloor

/-! # Disjoint directional corrections on an ordered cell -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a e : Fin n → ℝ} {k l : Fin n → ℤ} {z T b D L : ℝ}

lemma logFactor_anti {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hu : y < 1/2) :
    logFactor y ≤ logFactor x := by
  have h (t : ℝ) (ht : t ∈ Set.Icc x y) : |t| < 1/2 := by
    rw [abs_of_nonneg (hx.trans ht.1)]
    exact ht.2.trans_lt hu
  have hm : AntitoneOn logFactor (Set.Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (logFactor_deriv (h t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (logFactor_deriv (h t (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hi := h t (interior_subset ht)
    have ht' := hx.trans (Set.mem_Icc.mp (interior_subset ht)).1
    have hp := half_cos_pos hi
    rw [(logFactor_deriv hi).deriv, tan_eq_sin_div_cos]
    apply mul_nonpos_of_nonneg_of_nonpos pi_pos.le
    rw [sub_nonpos, le_div_iff₀ hp]
    have hh := tan_quartic (mul_nonneg pi_pos.le ht') (by nlinarith [pi_pos, le_abs_self t])
    linarith only [hh, show 0 ≤ cos (π*t)*(π*t)^3 by positivity]
  exact hm (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy

def sideLoss (e : Fin n → ℝ) := -∑ i, logFactor (max (e i) 0)

def jumpLoss (e : Fin n → ℝ) (w : Fin n → ℤ) :=
  -(mass w * logFactor (max (dot e (vec w)/mass w) 0))

lemma sideLoss_nonneg (he : ∀ i, |e i| < 1/2) : 0 ≤ sideLoss e := by
  unfold sideLoss
  apply neg_nonneg.mpr
  refine sum_nonpos fun i _ => ?_
  have hu : |max (e i) 0| < 1/2 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_lt ((le_abs_self _).trans_lt (he i)) (by norm_num)
  exact (logFactor_quartic hu).trans (by have := pow_nonneg (abs_nonneg (π*max (e i) 0)) 4
                                         rw [Even.pow_abs (by decide : Even 4)] at this
                                         linarith)

lemma jumpLoss_le (he : ∀ i, |e i| < 1/2) (hk : 0 ≤ k) (hm : 0 < mass k) :
    jumpLoss e k ≤ sideLoss e := by
  let p := fun i => max (e i) 0
  have hp (i) : |p i| < 1/2 := by
    rw [abs_of_nonneg (show 0 ≤ p i from le_max_right _ _)]
    exact max_lt ((le_abs_self _).trans_lt (he i)) (by norm_num)
  have hw (i : Fin n) : 0 ≤ vec k i := by
    unfold vec
    exact_mod_cast (show 0 ≤ k i from hk i)
  have h₁ : dot e (vec k) ≤ dot p (vec k) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i)
  have h₂ : 0 ≤ dot p (vec k) :=
    sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (hw i)
  obtain ⟨hu,hj⟩ := project_log hp hm
  have ha := logFactor_anti (le_max_right _ _)
    (max_le (div_le_div_of_nonneg_right h₁ hm.le) (div_nonneg h₂ hm.le)) ((abs_lt.mp hu).2)
  exact neg_le_neg (hj.trans (mul_le_mul_of_nonneg_left ha hm.le))

lemma sideLoss_add (e : Fin n → ℝ) :
    sideLoss (-e) + sideLoss e = -∑ i, logFactor (e i) := by
  unfold sideLoss
  rw [← neg_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases le_total 0 (e i) with h|h
  · simp [max_eq_right (neg_nonpos.mpr h), max_eq_left h, logFactor]
  · simp [max_eq_left (neg_nonneg.mpr h), max_eq_right h, logFactor]

lemma active_budget (ha : dot a a = 1) (hz : z ∈ excessSet a T b D L)
    {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ radius a (nearest a z)) :
    sideLoss (-miss a z) + sideLoss (miss a z) + (π^2/2)*(z-score a (nearest a z))^2 <
      (π^2/2)*(L^2-r^2) := by
  have h : dropCost (L^2) < product a z := hz.2
  rw [product_eq (excess_near hz).1.2, dropCost, exp_lt_exp, distSq_split ha, ← score,
    ← radius_sq ha] at h
  rw [sideLoss_add]
  linarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hl 2) (sq_nonneg π)]

lemma jumpLoss_flip (e : Fin n → ℝ) (w : Fin n → ℤ) : jumpLoss e (-w) = jumpLoss (-e) w := by
  have hh : dot e (vec (-w)) = dot (-e) (vec w) := by simp [dot,vec]
  rw [jumpLoss, jumpLoss, mass_neg, hh]

lemma edge_component (ha : dot a a = 1) (hk : nearest a z = k)
    (hm : 0 < mass (l-k)) :
    dot (miss a z) (vec (l-k))/mass (l-k) =
      (mass (l-k)-(score a l-score a k)^2+radius a k^2-radius a l^2)/(2*mass (l-k)) +
        (score a l-score a k)*(z-score a k)/mass (l-k) := by
  have h := radius_change ha k (l-k)
  rw [add_sub_cancel, score_sub] at h
  have he : miss a z = residual a k + (z-score a k) • a := by
    rw [miss, hk, residual, sub_smul]
    abel
  rw [he, dot_add_left, dot_smul_left, show dot a (vec (l-k)) = _ from (score_sub a l k)]
  field_simp
  linarith

end
end Halfspace.Two.Sel
