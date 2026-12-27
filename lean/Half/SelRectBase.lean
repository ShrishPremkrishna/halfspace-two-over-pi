import Half.SelConvex

/-! # Rectangle bounds for a projected half-cell, including the stopping rule -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

def offsetAt (i : ℕ) : ℝ := (i:ℝ)/200

lemma offset_grid (i : ℕ) : ((i*grid:ℕ):ℝ)/A = offsetAt i := by
  norm_num [grid,A,offsetAt]
  ring

lemma offset_mono : Monotone offsetAt :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

lemma mulUp_bound {u v : ℝ} {a b : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : u ≤ (a:ℝ)/Q) (hb : v ≤ (b:ℝ)/Q) : u*v ≤ (mulUp a b:ℝ)/Q := by
  have hq := qpos
  refine (mul_le_mul ha hb hv (hu.trans ha)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) hq.le)
  rw [Nat.cast_mul]
  ring

def rectIndex (p y m i : ℕ) := (p+y*(i*grid)/(m*A)-A)/100

lemma rect_index {p y m i : ℕ} {x u : ℝ} (hm : 0 < m)
    (hx : offsetAt i ≤ x) (hu : (p:ℝ)/A-1+(y/A)*x/m ≤ |u|) :
    (rectIndex p y m i:ℝ)/10000 ≤ |u| := by
  have ha := apos
  have h₀ : 0 < (m:ℝ) := by positivity
  unfold rectIndex
  refine (div_le_div_of_nonneg_right (down_le _ _) (by norm_num : 0 ≤ (10000:ℝ))).trans ?_
  rw [cast_cut,Nat.cast_add,Nat.cast_ofNat,← max_div_div_right (by norm_num : (0:ℝ) ≤ 100),
    ← max_div_div_right (by norm_num : (0:ℝ) ≤ 10000),zero_div,zero_div]
  apply max_le _ (abs_nonneg _)
  rw [← offset_grid] at hx
  have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ (y:ℝ)/A)) h₀.le
  have h₂ := down_le (y*(i*grid)) (m*A)
  rw [Nat.cast_mul y,Nat.cast_mul m] at h₂
  apply le_trans _ hu
  norm_num only [A,Nat.cast_ofNat] at h₁ h₂ ⊢
  field_simp at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end
end Halfspace.Two.Sel.Middle
