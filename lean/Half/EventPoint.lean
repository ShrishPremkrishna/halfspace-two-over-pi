import Half.EventMatch

/-! # The signed test conditional on group sums -/
namespace Halfspace.Two.Event
open Real Finset G
noncomputable section

private lemma cs_two {a b c d : ℝ} :
    (a*b+c*d)^2 ≤ (a^2+c^2)*(b^2+d^2) := by
  linarith only [sq_nonneg (a*d-b*c)]

lemma safe {H E B Q g b : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (he : E^2 ≤ B*Q) (hw : B+b^2 ≤ 0.7^2)
    (hc : 0.49 * (Q + (g*H)^2) ≤ H^2) :
    |E|+b*(g*|H|) ≤ |H| := by
  have hp : |E| ≤ √B * √Q := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs,mul_pow,sq_sqrt hB,sq_sqrt hQ]
  refine le_trans (add_le_add hp le_rfl) ?_
  apply le_of_sq_le_sq _ (abs_nonneg _)
  apply le_trans cs_two
  rw [sq_sqrt hB,sq_sqrt hQ,mul_pow,sq_abs]
  rw [mul_pow] at hc
  have hw' : B+b^2 ≤ 0.49 := by linarith only [hw]
  exact (mul_le_mul_of_nonneg_right hw' (by positivity)).trans hc

def score (H E b t a : ℝ) := Real.sign (H + E + b*a) * (H+t*a)

lemma switched {H E b t g : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hg : t*g ≤ 1)
    (hh : H ≠ 0) (he : |E|+b*(g*|H|) ≤ |H|) (a : ℝ) :
    (2*(t*g)-1)*|H| + t*Real.sign H*a ≤ score H E b t a := by
  unfold score
  rcases lt_or_gt_of_ne hh with h|h
  · rw [sign_of_neg h,abs_of_neg h]
    rw [abs_of_neg h] at he
    have hl := mul_le_mul_of_nonneg_right hg (neg_nonneg.mpr h.le)
    rcases lt_trichotomy (H+E+b*a) 0 with h'|h'|h'
    · rw [sign_of_neg h']; linarith only [hl]
    · rw [h',Real.sign_zero]
      have ha : g*(-H) ≤ a := by
        apply le_of_mul_le_mul_left _ hb
        linarith only [he,h',le_abs_self E]
      linarith only [hl,mul_le_mul_of_nonneg_left ha ht]
    · rw [sign_of_pos h']
      have ha : g*(-H) ≤ a := by
        apply le_of_mul_le_mul_left _ hb
        linarith only [he,h',le_abs_self E]
      linarith only [mul_le_mul_of_nonneg_left ha ht]
  · rw [sign_of_pos h,abs_of_pos h]
    rw [abs_of_pos h] at he
    have hl := mul_le_mul_of_nonneg_right hg h.le
    rcases lt_trichotomy (H+E+b*a) 0 with h'|h'|h'
    · rw [sign_of_neg h']
      have ha : g*H ≤ -a := by
        apply le_of_mul_le_mul_left _ hb
        linarith only [he,h',neg_le_abs E]
      linarith only [mul_le_mul_of_nonneg_left ha ht]
    · rw [h',Real.sign_zero]
      have ha : g*H ≤ -a := by
        apply le_of_mul_le_mul_left _ hb
        linarith only [he,h',neg_le_abs E]
      linarith only [hl,mul_le_mul_of_nonneg_left ha ht]
    · rw [sign_of_pos h']; linarith only [hl]

private lemma support_line {r B y d : ℝ} (hy : y^2 ≤ r) (hd : d^2 ≤ B)
    (hc : (y*d)^2 ≤ (r-y^2)*(B-d^2)) (c : ℝ) :
    (y+d*|c|)^2 ≤ r+B*c^2 := by
  have hu := sub_nonneg.mpr hy
  have hv := sub_nonneg.mpr hd
  have h : 2*(y*d)*|c| ≤ r-y^2+(B-d^2)*c^2 := by
    apply le_of_sq_le_sq _ (add_nonneg hu (mul_nonneg hv (sq_nonneg _)))
    rw [mul_pow,mul_pow,sq_abs]
    linarith only [sq_nonneg (r-y^2-(B-d^2)*c^2),mul_le_mul_of_nonneg_right hc (sq_nonneg c)]
  rw [add_sq,mul_pow,sq_abs]
  linarith only [h]

variable {i j k q : ℕ}
namespace Noise
variable (N : Noise i j k q) (x : Cube i) (y : Cube j) (z : Cube k)

lemma fallback {H E b t m : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    -|H|-t*|m| ≤ N.draw x y z (fun a => score H E b t (m+a)) := by
  let s := Real.sign (H+E+b*m)
  rw [← N.affine x y z (-|H|-t*|m|) (t*s)]
  apply N.mono
  intro a
  unfold score
  let p := Real.sign (H+E+b*(m+a))
  have aux (u v : ℝ) : -|v| ≤ Real.sign u * v := by
    rcases Real.sign_apply_eq u with h|h|h <;> rw [h] <;>
      linarith only [neg_le_abs v,le_abs_self v]
  have hp : -|H| ≤ p*H := aux _ _
  have hm : -|m| ≤ p*m := aux _ _
  have hs : s*a ≤ p*a := by
    have h₁ : s*(H+E+b*(m+a)) ≤ p*(H+E+b*(m+a)) := by
      unfold p
      rw [sign_mul_self']
      simpa only [mul_neg,abs_neg,neg_le_neg_iff] using aux (H+E+b*m) (-(H+E+b*(m+a)))
    have h₂ : p*(H+E+b*m) ≤ s*(H+E+b*m) := by
      unfold s
      rw [sign_mul_self']
      simpa only [mul_neg,abs_neg,neg_le_neg_iff] using aux (H+E+b*(m+a)) (-(H+E+b*m))
    apply le_of_mul_le_mul_left _ hb
    linarith only [h₁,h₂]
  change _ ≤ p*_
  linarith only [hp,mul_le_mul_of_nonneg_left hm ht,mul_le_mul_of_nonneg_left hs ht]

lemma primary {b t c L F r Y D : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hr' : 2*r ≤ 1) (hx : Rate i (total x) r)
    (hy : Rate j (total y) r) (hz : Rate k (total z) r)
    (hF : F^2 = L^2) (hn : N.size+c^2*L = 1)
    (hY : Y^2 ≤ r) (hD : D^2 ≤ L^2/2-r*L)
    (hC : (Y*D)^2 ≤ (r-Y^2)*(L^2/2-r*L-D^2)) :
    t*(Y+D*|c|) ≤ N.draw x y z (fun a => score 0 0 b t (c*F+a)) := by
  have h : Y+D*|c| ≤ √((c*F)^2+2*r*N.size) / √2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_pow c,hF]
    linarith only [support_line hY hD hC c,congrArg (r * ·) hn]
  refine (mul_le_mul_of_nonneg_left (h.trans (N.support x y z hr hr' hx hy hz _)) ht).trans ?_
  unfold draw score
  simp only [zero_add,sign_smul hb,mul_left_comm (Real.sign _) t,sign_mul_self',
    Ex_mul_left,Halfspace.Y.Matching.avg_mul]
  exact le_rfl

end Noise
end
end Halfspace.Two.Event
