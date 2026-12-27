import Half.SelSwitch

/-! # Choosing one directional correction for the whole cluster -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k w : Fin n → ℤ} {z : ℝ} {A : Set ℝ}

structure Cluster (a : Fin n → ℝ) (k : Fin n → ℤ) (T b D L H : ℝ) (A : Set ℝ) : Prop where
  unit : dot a a = 1
  center : Active a T b D L k
  piece : A ⊆ nearSet a T b D L
  near : ∀ z ∈ A, Nearby H k (nearest a z)
  least : ∀ z ∈ A, radius a k ≤ radius a (nearest a z)

structure Peak (a : Fin n → ℝ) (k : Fin n → ℤ) (A : Set ℝ) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  half : p ≤ 1/2
  dom : ∀ z ∈ A, direction a k (nearest a z-k) ≤ p
  attained : p = 0 ∨ ∃ w, 2 ≤ mass w ∧ direction a k w = p

variable {T b D L H p : ℝ}

lemma Cluster.change (h : Cluster a k T b D L H A) (hz : z ∈ A) (hne : nearest a z ≠ k) :
    ∃ j : ℕ, 0 < j ∧ mass (nearest a z-k) = 2*j := by
  obtain ⟨y,hy,he⟩ := h.center
  exact change_even (he ▸ positive_even hy.1.2) (positive_even (h.piece hz).1.2) hne

lemma Cluster.peak (h : Cluster a k T b D L H A)
    (h₀ : ∀ i, 0 ≤ a i) (hb : 0 < b) (hD : 0 < D) : ∃ p, Peak a k A p := by
  classical
  have hf : Set.Finite (nearest a '' A) := by
    refine (active_finite (T := T) (L := L) h₀ hb hD).subset ?_
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,h.piece hy,rfl⟩
  let S := insert k hf.toFinset
  obtain ⟨l,hl,hm⟩ := exists_max_image S (fun l => direction a k (l-k)) (insert_nonempty _ _)
  have hzero : direction a k (k-k) = 0 := by simp [direction, vec, dot]
  refine ⟨direction a k (l-k), ?_⟩
  have hpos := hm k (mem_insert_self k _)
  rw [hzero] at hpos
  have hu (y : ℝ) (hy : y ∈ A) := hm (nearest a y)
    (mem_insert_of_mem (hf.mem_toFinset.mpr ⟨y,hy,rfl⟩))
  by_cases he : l = k
  · rw [he, hzero]
    exact ⟨le_rfl, by norm_num, by simpa only [he, hzero] using hu, Or.inl rfl⟩
  obtain ⟨y,hy,rfl⟩ := hf.mem_toFinset.mp ((mem_insert.mp hl).resolve_left he)
  obtain ⟨j,hj,hd⟩ := h.change hy he
  have hm' : 2 ≤ mass (nearest a y-k) := by
    rw [hd]
    have : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hp : 0 < mass (nearest a y-k) := by linarith
  have hh := direction_upper (k := k) h.unit hp (by rw [add_sub_cancel]; exact h.least y hy)
  refine ⟨hpos, hh.trans (sub_le_self _ (by positivity)), hu, Or.inr ⟨_,hm',rfl⟩⟩

lemma home_sixth (ha : dot a a = 1) (hp : 0 < product a z)
    (hk : nearest a z = k) (hm : 2 ≤ mass w)
    (hl : p ≤ component a k w (z-score a k)) :
    product a z ≤ dropCost (radius a k^2 + (z-score a k)^2 +
      3.289 * (max p 0)^4 + 8.65*(max p 0)^6) := by
  obtain ⟨hy,hq⟩ := project_product hp (show 0 < mass w by linarith)
  have he : dot (miss a z) (vec w)/mass w = component a k w (z-score a k) := by
    have h : miss a z = residual a k + (z-score a k) • a := by
      rw [miss, hk, residual, sub_smul]
      abel
    rw [h, dot_add_left, dot_smul_left, add_div]
    rfl
  rw [he] at hy hq
  rw [distSq_split ha, hk, ← score, ← radius_sq ha] at hq
  refine hq.trans (exp_le_exp.mpr ?_)
  let t := component a k w (z-score a k)
  have ht : max p 0 ≤ |t| := max_le (hl.trans (le_abs_self _)) (abs_nonneg _)
  have hh (m : ℕ) (hm : Even m) : max p 0 ^ m ≤ t ^ m := by
    rw [← hm.pow_abs t]; exact pow_le_pow_left₀ (le_max_right _ _) ht _
  have hc := cos_sixth (x := π*t) (by
    rw [abs_mul, abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_left hy.le pi_pos.le).trans_eq (by ring))
  rw [← log_le_iff_le_exp (half_cos_pos hy)] at hc
  have h₁ : logFactor t ≤ -(π*t)^4/12 - (π*t)^6/45 := by unfold logFactor; linarith
  have h₂ : 3*3.289 ≤ π^2 := by nlinarith [pi_gt_d4]
  have h₃ : 45*8.65/4 ≤ π^4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) pi_gt_d4.le 4
    linarith
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ π^2*t^4 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ π^2*t^6 by positivity)
  have h₆ := mul_le_mul_of_nonneg_left (hh 4 (by decide)) (sq_nonneg π)
  have h₇ := mul_le_mul_of_nonneg_left (hh 6 (by decide)) (sq_nonneg π)
  have h₈ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ mass w by linarith)
  have h₉ := mul_le_mul_of_nonneg_right hm (show 0 ≤ (π*t)^4 by positivity)
  have h₁₀ := mul_le_mul_of_nonneg_right hm (show 0 ≤ (π*t)^6 by positivity)
  change _ + mass w * logFactor t ≤ _
  linarith only [h₄,h₅,h₆,h₇,h₈,h₉,h₁₀]

lemma Peak.home (h : Peak a k A p) (ha : dot a a = 1)
    (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) (hp : 0 < product a z) (hk : nearest a z = k) :
    product a z ≤ dropCost (radius a k^2 + (z-score a k)^2 +
      3.289 * (max (p-H*|z-score a k|) 0)^4 + 8.65*(max (p-H*|z-score a k|) 0)^6) := by
  rcases h.attained with rfl|⟨w,hm,he⟩
  · have hh := gaussian a z
    rw [distSq_split ha, hk, ← score, ← radius_sq ha, abs_of_pos hp, add_comm] at hh
    simpa only [dropCost, max_eq_right (sub_nonpos.mpr (mul_nonneg hH (abs_nonneg (z-score a k)))),
      zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 6 ≠ 0), mul_zero, add_zero]
      using hh
  · refine home_sixth ha hp hk hm ?_
    have hh := (abs_le.mp (component_move (x := z-score a k)
      (show 0 < mass w by linarith) (score_le hH hu w) k)).1
    rw [he, mul_right_comm H, mul_div_cancel_right₀ _ (show mass w ≠ 0 by linarith)] at hh
    linarith

end
end Halfspace.Two.Sel
