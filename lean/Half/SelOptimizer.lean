import Half.SelUnlistedCode

/-! # The clipped optimizer after exposing a maximum

The scalar problem uses unscaled micro-units. At the clipped real
optimizer the derivative has the right sign towards every feasible
point. A fourth-power tangent gives the value comparison directly. -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma bisect_spec {n l r k : ℕ} (hl : l^3 ≤ n) (hr : n < r^3) (hw : r-l ≤ 2^k) :
    let y := cubeBisect n k l r
    y^3 ≤ n ∧ n < (y+1)^3 := by
  induction k generalizing l r with
  | zero =>
    rw [cubeBisect]
    exact ⟨hl,hr.trans_le (Nat.pow_le_pow_left (by omega) _)⟩
  | succ k ih =>
    rw [cubeBisect]
    dsimp only
    rw [pow_succ] at hw
    split
    next h => exact ih h hr (by omega)
    next h => exact ih hl (lt_of_not_ge h) (by omega)

lemma root_exists {j : ℕ} (hj : j ≤ 84) :
    ∃ y : ℝ, (cubeRoot j:ℝ)/A ≤ y ∧ y ≤ ((cubeRoot j+1:ℕ):ℝ)/A ∧ y^3 = j := by
  let l := cubeRoot j
  have h : l^3 ≤ j*A^3 ∧ j*A^3 < (l+1)^3 :=
    bisect_spec (l := 0) (r := 8*A) (k := 24) (by simp)
      ((Nat.mul_le_mul_right _ hj).trans_lt (by decide)) (by decide)
  have ha := apos
  have hl : ((l:ℝ)/A)^3 ≤ j := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast h.1
  have hr : (j:ℝ) ≤ (((l+1:ℕ):ℝ)/A)^3 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast h.2.le
  have hh : (l:ℝ)/A ≤ ((l+1:ℕ):ℝ)/A := by gcongr; omega
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hh
    (show ContinuousOn (fun x : ℝ => x^3) _ by fun_prop)
    (show (j:ℝ) ∈ Set.Icc _ _ from ⟨hl,hr⟩)
  exact ⟨y,hy.1,hy.2,he⟩

def optimum (v j s y l h : ℝ) := min h (max l (v*y/(s+j*y)))

lemma clipped_sign {v j s y l h x : ℝ} (hj : 0 ≤ j) (hs : 0 < s) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxh : x ≤ h) (he : y^3 = j) :
    let t := optimum v j s y l h
    0 ≤ ((s*t)^3-j*(max (v-j*t) 0)^3)*(x-t) := by
  let t := optimum v j s y l h
  have ht : 0 ≤ t := le_min (hl.trans (hlx.trans hxh)) (le_max_of_le_left hl)
  have hf : 0 < s+j*y := by positivity
  change 0 ≤ ((s*t)^3-j*(max (v-j*t) 0)^3)*(x-t)
  rcases lt_trichotomy t x with h₁|h₁|h₁
  · apply mul_nonneg _ (sub_nonneg.mpr h₁.le)
    have h₂ : max l (v*y/(s+j*y)) < x := (min_lt_iff.mp h₁).resolve_left (not_lt.mpr hxh)
    have h₃ : v*y/(s+j*y) ≤ t := le_min ((le_max_right _ _).trans (h₂.le.trans hxh))
      (le_max_right _ _)
    rw [div_le_iff₀ hf] at h₃
    have hh : y*max (v-j*t) 0 ≤ s*t := by
      rw [mul_max_of_nonneg _ _ hy,mul_zero]
      exact max_le (by linarith only [h₃]) (by positivity)
    exact sub_nonneg.mpr (by
      have hm := pow_le_pow_left₀ (by positivity) hh 3
      rwa [mul_pow y,he] at hm)
  · rw [h₁,sub_self,mul_zero]
  · apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr h₁.le)
    have h₂ : x < max l (v*y/(s+j*y)) := h₁.trans_le (min_le_right _ _)
    have h₃ := (lt_max_iff.mp h₂).resolve_left (not_lt.mpr hlx)
    have h₄ : t ≤ v*y/(s+j*y) := (min_le_right _ _).trans (max_le (hlx.trans h₃.le) le_rfl)
    rw [le_div_iff₀ hf] at h₄
    have hh : s*t ≤ y*max (v-j*t) 0 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hy)
      linarith only [h₄]
    exact sub_nonpos.mpr (by
      have hm := pow_le_pow_left₀ (by positivity) hh 3
      rwa [mul_pow y,he] at hm)

lemma clipped_min {v j s y l h x : ℝ} (hj : 0 ≤ j) (hs : 0 < s) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxh : x ≤ h) (he : y^3 = j) :
    let t := optimum v j s y l h
    t^4 + (max (v-j*t) 0)^4/s^3 ≤ x^4+(max (v-j*x) 0)^4/s^3 := by
  let t := optimum v j s y l h
  let u := max (v-j*t) 0
  let w := max (v-j*x) 0
  have h₀ : 0 ≤ u := le_max_right _ _
  have h₁ : u^3*(u-j*(x-t)) ≤ u^3*w := by
    by_cases h : v-j*t ≤ 0
    · simp [u,max_eq_right h]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold u w
    rw [max_eq_left (le_of_not_ge h)]
    exact le_trans (le_of_eq (by ring)) (le_max_left _ _)
  have h₂ : 0 ≤ ((s*t)^3-j*u^3)*(x-t) := clipped_sign hj hs hy hl hlx hxh he
  change t^4+u^4/s^3 ≤ x^4+w^4/s^3
  field_simp
  linarith only [h₁,h₂,fourth_line w u,mul_le_mul_of_nonneg_left
    (fourth_line x t) (pow_nonneg hs.le 3)]

end
end Halfspace.Two.Sel.Middle
