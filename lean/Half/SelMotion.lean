import Half.SelPeak

/-! # The displacement range and the possible jumps in one cluster -/

namespace Halfspace.Two.Sel
open Real Finset MeasureTheory
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k w : Fin n → ℤ} {z : ℝ} {A : Set ℝ}
  {T b D L H R p : ℝ} {J : ℕ}

/-- A polynomial test excluding the first unavailable even mass and all
larger masses on the small branch. -/
def Cut (H p : ℝ) (J : ℕ) : Prop :=
  1/2 < H^2*(2*J+2) ∨ p^2 < (2*J+2)*(1-H^2*(2*J+2))

lemma Cut.bound (hc : Cut H p J) (ha : dot a a = 1) (hH : 0 ≤ H)
    (hu : ∀ i, |a i| ≤ H) (hn : H^2*mass w ≤ 1/2) (hr : radius a w ≤ p)
    {j : ℕ} (hm : mass w = 2*j) : j ≤ J := by
  by_contra! hj
  have h₀ : (J:ℝ)+1 ≤ j := by exact_mod_cast hj
  have hl : 2*J+2 ≤ mass w := by linarith
  have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg H)
  rcases hc with h|h
  · linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) (score_le hH hu w) 2
  rw [sq_abs] at hs
  have hp := pow_le_pow_left₀ (radius_nonneg _ _) hr 2
  rw [radius_sq ha] at hp
  have hv : 0 ≤ 1-H^2*(mass w+(2*J+2)) := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr hl) hv, h, hp, hs]

lemma Cluster.mass_bound (h : Cluster a k T b D L H A)
    (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) (hd : L < D) (hl : 0 ≤ L)
    (hr : radius a k ≤ R) (hc : Cut H (L+R) J) (hz : z ∈ A) :
    ∃ j : ℕ, j ≤ J ∧ mass (nearest a z-k) = 2*j := by
  by_cases he : nearest a z = k
  · exact ⟨0, Nat.zero_le _, by simp [he, mass, vec, dot]⟩
  obtain ⟨j,hj,hm⟩ := h.change hz he
  have hn := h.near z hz
  rw [Nearby, ← neg_sub (nearest a z) k, mass_neg] at hn
  have hy := (near_center h.unit (h.piece hz) hl hd).1
  have hp := (radius_sub h.unit (nearest a z) k).trans (add_le_add hy.rad hr)
  exact ⟨j, hc.bound h.unit hH hu hn hp hm, hm⟩

lemma Cluster.shift (h : Cluster a k T b D L H A)
    (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) (hd : L < D) (hl : 0 ≤ L)
    (hr : radius a k ≤ R) (hc : Cut H (L+R) J) (hz : z ∈ A) :
    |score a (nearest a z)-score a k| ≤ 2*J*H := by
  obtain ⟨j,hj,hm⟩ := h.mass_bound hH hu hd hl hr hc hz
  rw [← score_sub]
  refine (score_le hH hu _).trans ?_
  rw [hm, mul_comm H]
  gcongr

lemma Cluster.window (h : Cluster a k T b D L H A)
    (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) (hd : L < D) (hl : 0 ≤ L)
    (hr : radius a k ≤ R) (hc : Cut H (L+R) J) (hz : z ∈ A) :
    |z-score a k| ≤ L + 2*J*H ∧ product a z ≤
      dropCost (radius a k^2 + (max (|z-score a k| - 2*J*H) 0)^2) := by
  have ht := h.shift hH hu hd hl hr hc hz
  have h₁ := (near_center h.unit (h.piece hz) hl hd).2
  have h₂ := abs_sub_le z (score a (nearest a z)) (score a k)
  refine ⟨h₂.trans (add_le_add h₁ ht), ?_⟩
  refine (le_abs_self _).trans ((gaussian a z).trans (drop_anti ?_))
  rw [distSq_split h.unit, ← score, ← radius_sq h.unit, add_comm (radius a k ^ 2)]
  refine add_le_add ?_ (pow_le_pow_left₀ (radius_nonneg _ _) (h.least z hz) _)
  rw [← sq_abs (z-score a (nearest a z))]
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le (by linarith) (abs_nonneg _)) 2

/-- The three competing upper bounds for a change with mass m. A is
the available projection bound, and B is a lower estimate of √m. -/
def ceiling (m A B R q y : ℝ) :=
  let t := min A y
  min (min (q + A*y/m) (R/B + A*y/m)) (1/2 + (2*t*y-t^2)/(2*m))

lemma cap_mono {x y u : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hu : 0 ≤ u) :
    2*min u x*x - (min u x)^2 ≤ 2*min u y*y - (min u y)^2 := by
  have h₀ := le_min hu hx
  have h₁ := min_le_right u y
  have h₂ := min_le_min_left u hy
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]

lemma component_upper {x y q M B : ℝ} (ha : dot a a = 1) (hm : 0 < mass w)
    (hr : radius a k ≤ radius a (k+w)) (ht : |score a w| ≤ M) (hB : 0 < B)
    (hB' : B^2 ≤ mass w) (hR : radius a k ≤ R) (hq : direction a k w ≤ q) (hy : |x| ≤ y) :
    component a k w x ≤ ceiling (mass w) M B R q y := by
  have hM := (abs_nonneg _).trans ht
  have hh := (abs_le.mp (component_move (x := x) hm ht k)).2
  have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy hM) hm.le
  have hs : direction a k w ≤ R/B := by
    refine ((le_abs_self _).trans (direction_cs ha hm k)).trans ?_
    exact (div_le_div_of_nonneg_left (radius_nonneg _ _) hB ((le_sqrt hB.le hm.le).mpr hB')).trans
      (div_le_div_of_nonneg_right hR hB.le)
  refine le_min (le_min (by linarith) (by linarith)) ((component_cap ha hm hr ht).trans ?_)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (cap_mono (abs_nonneg _) hy hM)
    (by positivity))

end
end Halfspace.Two.Sel
