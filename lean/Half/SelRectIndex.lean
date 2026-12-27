import Half.SelRectBase

/-! # Multiplying the rounded directional factors -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma gPower_aux {m a b c : ℕ} {v : ℝ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (ha : v^2 ≤ (a:ℝ)/Q) (hb : v^4 ≤ (b:ℝ)/Q) (hc : v^6 ≤ (c:ℝ)/Q) :
    v^m ≤ ((if m == 2 then a else if m == 4 then b else c : ℕ):ℝ)/Q := by
  rcases hm with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc

lemma gPower_mul {m g : ℕ} {v : ℝ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (hv : 0 ≤ v) (hg : v ≤ (g:ℝ)/Q) :
    let u := mulUp g g
    v^m ≤ ((if m == 2 then u else if m == 4 then mulUp u u else mulUp (mulUp u u) u : ℕ):ℝ)/Q := by
  let u := mulUp g g
  have hh : v^2 ≤ (u:ℝ)/Q := by
    rw [pow_two]
    exact mulUp_bound hv hv hg hg
  have h₄ : v^4 ≤ (mulUp u u:ℝ)/Q := by
    rw [show v^4 = v^2*v^2 by ring]
    exact mulUp_bound (sq_nonneg _) (sq_nonneg _) hh hh
  have h₆ : v^6 ≤ (mulUp (mulUp u u) u:ℝ)/Q := by
    rw [show v^6 = v^4*v^2 by ring]
    exact mulUp_bound (pow_nonneg hv _) (sq_nonneg _) h₄ hh
  exact gPower_aux hm hh h₄ h₆

lemma gPower_bound {m i : ℕ} {u : ℝ} (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (hu : |u| < 1/2) (hi : (i:ℝ)/10000 ≤ |u|) :
    exp (logFactor u)^m ≤ (gPower i m:ℝ)/Q := by
  unfold gPower
  exact gPower_mul hm (exp_pos _).le (gUp_project hu hi)

end
end Halfspace.Two.Sel.Middle
