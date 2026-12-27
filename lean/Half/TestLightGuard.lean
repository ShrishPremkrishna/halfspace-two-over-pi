import Half.TestLight

/-! # Square-root witnesses for the light test

z and m are rounded down, v and y up. All four share scale t. -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups}

structure LightPlan where
  t : ℤ
  z : ℤ
  m : ℤ
  v : ℤ
  y : ℤ

abbrev lowerCheck (g : Groups) (t x a : ℤ) : Prop :=
  2 * 10^14 * (x * 2 ^ size g)^2 ≤ 314159265358979 * energy g * (a*t)^2

def lightGuard (g : Groups) (p : LightPlan) : Bool :=
  let q := 10*p.m + 7*(p.y-p.v)
  decide (total g = 2 * center g ∧ 0 < energy g ∧ 0 < count g ∧ 0 < p.t ∧
    lowerCheck g p.t p.z (count g) ∧ lowerCheck g p.t p.m (first g) ∧
    0 ≤ p.v ∧ 314159265359 * errSq g * p.t^2 ≤
      2 * 10^11 * energy g * (p.v * 2^size g)^2 ∧
    0 < q ∧ energy g * (100 * energy g + 49) * p.t^2 < q^2)

private lemma lower {x a b d t : ℝ} (hb : 0 < b) (hd : 0 < d) (ht : 0 < t)
    (ha : 0 ≤ a/b)
    (hl : 2 * 10^14 * (x*b)^2 ≤ 314159265358979 * d * (a*t)^2) :
    x/t ≤ √(π*d/2) * (a/b) := by
  have hπ : (314159265358979 : ℝ) ≤ 10^14 * π := by linarith [pi_gt_d20]
  have hh := hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ hd.le)
    (sq_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) ha)
  rw [mul_pow, sq_sqrt (by positivity)]
  field_simp
  linarith only [hh]

private lemma upper {x c b d e t : ℝ} (hb : 0 < b) (hd : 0 < d) (ht : 0 < t)
    (hx : 0 ≤ x) (hc : c^2 ≤ e / (d*b)^2)
    (hv : 314159265359 * e * t^2 ≤ 2 * 10^11 * d * (x*b)^2) :
    -(x/t) ≤ √(π*d/2) * c := by
  have hπ : 10^11 * π ≤ (314159265359 : ℝ) := by linarith [pi_lt_d20]
  have he : 0 ≤ e := by
    simpa using (le_div_iff₀ (by positivity : 0 < (d*b)^2)).mp ((sq_nonneg _).trans hc)
  have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ he) (sq_nonneg _)).trans hv
  rw [neg_le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [neg_sq, mul_pow, sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ π*d/2)).trans ?_
  field_simp
  linarith only [hh]

private lemma target {d t m v y : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hq : 0 < 10*m+7*(y-v)) (hs : d*(100*d+49)*t^2 < (10*m+7*(y-v))^2) :
    √(π*d/2) * √((d + 0.70^2)*(2/π)) < m/t + 0.70 * (-(v/t) + y/t) := by
  rw [show m/t + 0.70 * (-(v/t) + y/t) = (10*m+7*(y-v)) / (10*t) by ring]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  field_simp
  linarith only [hs]

theorem light_valid {p : LightPlan} (hw : Matches w g) (hc : lightGuard g p = true) :
    LightBounds (block w) (p.z / (p.t : ℝ)) (p.y / (p.t : ℝ)) := by
  obtain ⟨he,hd,hz,ht,h₁,h₂,hv,h₃,hq,hs⟩ := of_decide_eq_true hc
  unfold lowerCheck at h₁ h₂
  have hd' : 0 < (energy g : ℝ) := by exact_mod_cast hd
  have ht' : 0 < (p.t : ℝ) := by exact_mod_cast ht
  have hb : 0 < (2:ℝ)^size g := by positivity
  refine ⟨by rw [hw.energy_eq]; exact hd', by rw [hw.prob_eq he]; positivity, ?_, ?_⟩
  · rw [normFactor, hw.energy_eq, hw.prob_eq he]
    exact lower hb hd' ht' (by positivity) (by exact_mod_cast h₁)
  · intro u ho hu
    have hf : 0 ≤ (first g : ℝ) / 2^size g := by
      rw [← hw.first_eq he]; exact Ex_nonneg fun _ => abs_nonneg _
    have hm := lower (x := p.m) hb hd' ht' hf (by exact_mod_cast h₂)
    have hv' := upper (x := p.v) hb hd' ht' (by positivity)
      (drift_sq hw he hd hz ho hu) (by exact_mod_cast h₃)
    rw [normFactor, hw.energy_eq, hw.first_eq he]
    refine (target (m := p.m) (v := p.v) (y := p.y) hd' ht' ?_ ?_).trans_le
      (add_le_add hm (mul_le_mul_of_nonneg_left (add_le_add hv' le_rfl) (by norm_num)))
    · exact_mod_cast hq
    · exact_mod_cast hs

end Halfspace.Two.Test
