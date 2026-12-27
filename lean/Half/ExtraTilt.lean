import Half.FourLightWin
import Half.TwoTilt

/-! # Four ones with two or four twos at radius .70 -/
namespace Halfspace.Two.FourEven
open Real Finset G Y
noncomputable section
variable {g : ℝ}

lemma tight_pi : 2/π ≤ (2:ℝ)/3.14159265358 :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20])

lemma safe_two (x : Cube 2) (y : Cube 4) (hx : value x y ≠ 0) :
    |total x-2*2/(4*2+4:ℝ)*value x y| ≤ 0.67*|value x y| := by
  rcases Pair.total_two x with h | h | h <;>
    rcases (light_values y).2 with k | k | k | k | k <;>
    revert hx <;> simp only [value,h,k] <;> norm_num [abs_of_pos,abs_of_neg]

lemma safe_four (x : Cube 4) (y : Cube 4) (hx : value x y ≠ 0) :
    |total x-2*4/(4*4+4:ℝ)*value x y| ≤ 0.61*|value x y| := by
  rcases (light_values x).2 with h | h | h | h | h <;>
    rcases (light_values y).2 with k | k | k | k | k <;>
    revert hx <;> simp only [value,h,k] <;> norm_num [abs_of_pos,abs_of_neg]

lemma safe_of {h : ℕ} {k r : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r) (hk : r*g*k ≤ 0.85)
    (x : Cube h) (y : Cube 4) {z : ℝ} (hz : |z| ≤ k*|value x y|) :
    r*(g*|z|) ≤ 0.85*|value x y| := by
  have h1 := mul_le_mul_of_nonneg_left hz (mul_nonneg hr hg)
  have h2 := mul_le_mul_of_nonneg_right hk (abs_nonneg (value x y))
  linarith only [h1,h2]

theorem extra2 : MixedAt 2 4 0.7 := by
  let g := √((3:ℝ)/2)
  have hg : 0 < g := by unfold g; positivity
  have hg' : g^2 = 3/2 := sq_sqrt (by norm_num)
  have hgu : g ≤ 1.225 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hp : pn 2 = 1/2 := Pair.pn_two
  have hp4 : pn 4 = 3/8 := by norm_num [pn,Nat.choose]
  intro q₀
  refine Tilt.mixed_tilt (g := g) (by norm_num) (by decide) (by decide) hg
    (by push_cast; linarith only [hg']) (μ := 0.7) (Y := 0.109) (A := 0.0508) (B := pn 2*pn 4*(2/3))
    (l := 0) (b := 1) le_rfl ?_ ?_ ?_ (Pair.common (by norm_num) (by decide)) ?_ (by norm_num)
    ?_ ?_ ?_
  · rw [(moments (by norm_num) (by decide)).1,hp]
    rw [sqrt_lt' (by norm_num)]
    push_cast
    norm_num
    linarith [tight_pi]
  · intro x y hv
    push_cast
    exact safe_of hg.le (by norm_num) (by linarith only [hgu]) x y (safe_two x y hv)
  · have := lower le_rfl (by decide) hg (by push_cast; linarith only [hg'])
    rw [hp] at this
    push_cast at this ⊢
    linarith only [this]
  · rw [hp,hp4]; norm_num
  · rw [hp,hp4]; norm_num
  · rw [hp,hp4]; norm_num
  · intro q V s _ _ _ ha hb; exact (hb.not_ge ha).elim

theorem extra4 : MixedAt 4 4 0.7 := by
  let g := √((5:ℝ)/4)
  have hg : 0 < g := by unfold g; positivity
  have hg' : g^2 = 5/4 := sq_sqrt (by norm_num)
  have hgu : g ≤ 1.12 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hgl : 1 ≤ g := le_sqrt_of_sq_le (by norm_num)
  have hp4 : pn 4 = 3/8 := by norm_num [pn,Nat.choose]
  intro q₀
  refine Tilt.mixed_tilt (g := g) (by norm_num) (by decide) (by decide) hg
    (by push_cast; linarith only [hg']) (μ := 0.7) (Y := 9/128) (A := 0.04) (B := pn 4*pn 4/2)
    (l := 0) (b := 1) le_rfl ?_ ?_ ?_
    (fun v u b hv hu hnorm => Tilt.common_half (by norm_num) (by norm_num) (by decide)
      (by decide) v u b hv hu hnorm) ?_ (by norm_num) ?_ ?_ ?_
  · rw [(moments (by norm_num) (by decide)).1,hp4]
    rw [sqrt_lt' (by norm_num)]
    push_cast
    norm_num
    linarith [tight_pi]
  · intro x y hv
    push_cast
    exact safe_of hg.le (by norm_num) (by linarith only [hgu]) x y (safe_four x y hv)
  · obtain ⟨h1,h2,h3⟩ := moments (h := 4) (by norm_num) (by decide)
    rw [h1,h2,h3,hp4]
    push_cast
    norm_num [abs_of_pos]
    linarith only [hgl]
  · rw [hp4]; norm_num
  · rw [hp4]; norm_num
  · rw [hp4]; norm_num
  · intro q V s _ _ _ ha hb; exact (hb.not_ge ha).elim

end
end Halfspace.Two.FourEven
