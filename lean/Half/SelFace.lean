import Half.SelProfit

/-! # The common oriented inequality for either end of a short edge

x is displacement in the direction of the other cell. At the incoming
end both the direction of the jump and the sign of x are reversed. -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

def axis (m t r R : ℝ) := (m-t^2+r^2-R^2)/(2*m)

structure Face (l m : ℕ) (q t x loss : ℝ) : Prop where
  mass : 0 < m
  radial : l < L
  pos : 0 ≤ t
  window : |x| ≤ (reach l:ℝ)/A
  half : q+t*x/m < 1/2
  room : loss+π^2/2*x^2 ≤ allowance l
  line : ∀ w ∈ lines, (m:ℝ)*(w.k/A*q-w.c/A)+(w.k/A)*t*x ≤ loss

variable {n : ℕ} {a : Fin n → ℝ} {k j : Fin n → ℤ} {H β z : ℝ}
  {l m : ℕ} {q t x loss : ℝ}

lemma oriented_face (ha : Path.Normalized a H β)
    (hz : z ∈ Path.part a 2.8 β (1/(2*H)) 1.06 k)
    (hl : l < L) (hr : (l:ℝ)/A ≤ radius a k)
    (hm : mass (j-k) = m) (hm' : 0 < m) (ht : 0 ≤ t)
    (hx : x^2 = (z-score a k)^2)
    (he : dot (miss a z) (vec (j-k))/mass (j-k) = q+t*x/m) :
    Face l m q t x (Path.loss a k j z) := by
  have hp := (excess_near hz.1).1.2
  have h₁ : 0 < mass (j-k) := by rw [hm]; positivity
  have h₂ := project_product hp h₁
  rw [he,hm] at h₂
  have h₃ : (z-score a k)^2+radius a k^2 = distSq a z := by
    rw [distSq_split ha.unit,hz.2,radius_sq ha.unit]; rfl
  have hd : distSq a z ≤ 1.06^2 := (excess_near hz.1).2
  have ha' := apos
  have h₄ := pow_le_pow_left₀ (by positivity) hr 2
  have h₅ := (le_abs_self _).trans_lt h₂.1
  have hm₀ : 0 < (m:ℝ) := by positivity
  rw [Path.loss,jumpLoss,he,hm]
  refine ⟨hm',hl,ht,reach_bound hl.le (by linarith only [hx,h₃,hd,h₄]),h₅,?_,?_⟩
  · have h₆ := exp_lt_exp.mp (lt_of_lt_of_le hz.1.2 h₂.2)
    have h₇ : logFactor (q+t*x/m) ≤ logFactor (max (q+t*x/m) 0) := by
      rcases le_total 0 (q+t*x/m) with h|h
      · rw [max_eq_left h]
      rw [max_eq_right h,show logFactor 0 = 0 by simp [logFactor]]
      exact (logFactor_quartic h₂.1).trans
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
    rw [allowance,Path.room,hx]
    rw [← h₃] at h₆
    linarith only [h₆,mul_le_mul_of_nonneg_left h₇ hm₀.le,
      mul_le_mul_of_nonneg_left h₄ (sq_nonneg π)]
  · intro w hw
    have h := mul_le_mul_of_nonneg_left (lines_ok w hw _ h₅) hm₀.le
    rw [mul_neg] at h
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring

variable {p : Param} {r s : Row} {M : ℕ}

def frontQ (a : Fin n → ℝ) (k j : Fin n → ℤ) (M : ℕ) :=
  axis M (score a j-score a k) (radius a k) (radius a j)

namespace Pair
variable (e : Pair p a H β k j r s M)
include e

lemma front (hl : r.l < L) (hz : z ∈ Path.part a 2.8 β (1/(2*H)) 1.06 k) :
    Face r.l M (frontQ a k j M) (score a j-score a k) (z-score a k) (Path.loss a k j z) := by
  refine oriented_face e.norm hz hl e.row.lower e.mass_eq e.mass_pos
    (sub_nonneg.mpr e.inc.le) rfl ?_
  rw [edge_component e.norm.unit hz.2 (by rw [e.mass_eq]; exact_mod_cast e.mass_pos),e.mass_eq]
  rfl

lemma reversed_mass : mass (k-j) = M := by
  rw [← neg_sub j k,mass_neg,e.mass_eq]

lemma back (hl : s.l < L) (hz : z ∈ Path.part a 2.8 β (1/(2*H)) 1.06 j) :
    Face s.l M (frontQ a j k M) (score a j-score a k) (-(z-score a j)) (Path.loss a j k z) := by
  refine oriented_face e.norm hz hl e.next.lower e.reversed_mass e.mass_pos
    (sub_nonneg.mpr e.inc.le) (neg_sq _) ?_
  rw [edge_component e.norm.unit hz.2 (by rw [e.reversed_mass]; exact_mod_cast e.mass_pos),
    e.reversed_mass,frontQ,axis]
  ring

end Pair
end
end Halfspace.Two.Sel.Middle
