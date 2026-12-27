import Half.SelRectIndex

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

def travel (left : Bool) (c x : ℝ) := if left then c-x else c+x

def Projected {n : ℕ} (m : ℕ) (y p : ℕ) (a : Fin n → ℝ) (z x : ℝ) :=
  ∃ u : ℝ, |u| < 1/2 ∧ (p:ℝ)/A-1+(y/A)*x/m ≤ |u| ∧
    product a z ≤ dropCost (distSq a z)*exp (logFactor u)^m

variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {H β z x : ℝ}
  {l p y m i : ℕ}

lemma unprojected (a : Fin n → ℝ) (z x : ℝ) : Projected 2 0 A a z x := by
  refine ⟨0,by norm_num,?_,?_⟩
  · simp [div_self apos.ne']
  simpa only [show logFactor 0 = 0 by simp [logFactor],exp_zero,one_pow,mul_one]
    using (show product a z ≤ dropCost (distSq a z) from (le_abs_self _).trans (gaussian _ _))

lemma gauss_rect (ha : Path.Normalized a H β) (hz : nearest a z = k)
    (hl : (l:ℝ)/A ≤ radius a k) (he : (z-score a k)^2 = x^2) (hx : offsetAt i ≤ x) :
    dropCost (distSq a z) ≤ (gauss (l*l+(i*grid)^2):ℝ)/Q := by
  have hA := apos
  rw [← offset_grid] at hx
  refine (drop_anti ?_).trans (gauss_code _)
  rw [distSq_split ha.unit,hz,← score,← radius_sq ha.unit,he,Nat.cast_add,Nat.cast_mul l,
    Nat.cast_pow,aa_sq,add_div,← pow_two,← div_pow,← div_pow,add_comm]
  exact add_le_add (pow_le_pow_left₀ (by positivity) hx 2) (pow_le_pow_left₀ (by positivity) hl 2)

lemma rect_bound (ha : Path.Normalized a H β) (hz : nearest a z = k)
    (hl : (l:ℝ)/A ≤ radius a k) (he : (z-score a k)^2 = x^2) (hx : offsetAt i ≤ x)
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (hp : Projected m y p a z x) :
    max (product a z-dropCost (1.06^2)) 0 ≤ (rect l p y m i:ℝ)/Q := by
  obtain ⟨u,hu,h₁,h₂⟩ := hp
  have hh := mulUp_bound (show 0 ≤ dropCost (distSq a z) from (exp_pos _).le)
    (by positivity : 0 ≤ exp (logFactor u)^m) (gauss_rect ha hz hl he hx)
    (gPower_bound hm hu (rect_index (by omega) hx h₁))
  unfold rect
  dsimp only
  rw [cast_cut,← max_div_div_right qpos.le,zero_div,sub_div]
  exact max_le_max (sub_le_sub (h₂.trans hh) floor_lower_code) le_rfl

lemma stop_rule (f : ℕ → ℕ) (n i : ℕ) :
    stopOffset f n i ≤ i+n ∧
      (stopOffset f n i = i+n ∨ f (stopOffset f n i) = 0) := by
  induction n generalizing i with
  | zero => simp [stopOffset]
  | succ n ih =>
    rw [stopOffset]
    split
    next h => exact ⟨by omega,Or.inr (by simpa using h)⟩
    simpa only [show i+1+n = i+(n+1) by omega] using ih (i+1)

end
end Halfspace.Two.Sel.Middle
