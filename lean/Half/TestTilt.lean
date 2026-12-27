import Half.TestBand
import Half.FlatTilt

/-! # The pair tilt for general blocks

The off-tie comparison is independent of the covariance estimate.
On ties we only need a lower bound on the absolute moment of the
remainder where the pair cancels. -/
namespace Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v e u : Fin n → ℝ}
variable {α β r t N δ η y z : ℝ}

structure Tilt (k : Fin n → ℤ) (v e u : Fin n → ℝ) (N α β : ℝ) : Prop where
  pos : 0 < N
  e_perp : dot (vec k) e = 0
  u_perp : dot (vec k) u = 0
  e_unit : dot e e = 1
  u_unit : dot u u = 1
  orth : dot e u = 0
  circle : α^2+β^2 = 1
  beta : 0 < β
  split : v = α • e + β • u
  pair : ∀ x, lin (vec k) x = 0 → Real.sign (lin e x) = N/2 * lin e x

def cancellation (k : Fin n → ℤ) (e u : Fin n → ℝ) :=
  tied k (fun x => |lin u x| * (if lin e x = 0 then 1 else 0))

def Limited (k : Fin n → ℤ) (e : Fin n → ℝ) (r : ℝ) :=
  ∀ x, lin (vec k) x ≠ 0 → 0.70 * |lin e x| ≤ r * |lin (vec k) x|

lemma Tilt.safe (h : Tilt k v e u N α β)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r^2+t^2=1) (hle : r ≤ α)
    (hs : Limited k e r) :
    Safe 0.70 (vec k) v (r • e + t • u) := by
  have he := h.circle
  have hle' : β ≤ t := by
    apply le_of_sq_le_sq _ ht
    linarith [pow_le_pow_left₀ hr hle 2]
  have hn : 0 ≤ α*t-r*β :=
    sub_nonneg.mpr (Y.trial_order (hr.trans hle) ht hr he hrt hle)
  have hcs : α*r+β*t ≤ 1 := by linarith [sq_nonneg (α-r), sq_nonneg (β-t)]
  have hd : (α*t-r*β)*r ≤ t-β := by
    linarith only [mul_le_mul_of_nonneg_left hcs ht, congrArg (fun z => z*β) hrt]
  refine ⟨β,t,h.beta,hle',fun x hx => ?_⟩
  rw [h.split, lin_add, lin_smul, lin_smul, lin_add, lin_smul, lin_smul,
    show β * (r * lin e x + t * lin u x) - t * (α * lin e x + β * lin u x) =
      -((α*t-r*β) * lin e x) by ring, abs_neg, abs_mul, abs_of_nonneg hn, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hs x hx) hn).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _))

def tiltCoeff (δ η r : ℝ) := r-(1+r)*δ/2-(1-r)*η/2

theorem Tilt.bound (h : Tilt k v e u N α β) (hl : Low k v y)
    (hb : Band k δ η) (hz : z ≤ cancellation k e u)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r^2+t^2=1) (hle : r ≤ α)
    (hs : Limited k e r) : N/2 * tiltCoeff δ η r + t*z < y := by
  let a := r • e + t • u
  have ha : dot (vec k) a = 0 := by
    simp [a, dot_add_right, dot_smul_right, h.e_perp, h.u_perp]
  have hu : dot a a = 1 := by
    simp only [a, dot_add_self, dot_smul_left, dot_smul_right, h.e_unit, h.u_unit, h.orth]
    linarith only [hrt]
  have he : dot e a = r := by simp [a, dot_add_right, dot_smul_right, h.e_unit, h.orth]
  have hp : tiltCoeff δ η r ≤ tied k (fun x => lin e x * lin a x) := by
    have hh := hb.polar h.e_perp ha
    rw [dot_add_self, dot_sub_self, hu, h.e_unit, he] at hh
    unfold tiltCoeff
    linarith only [hh]
  have hn := h.pos
  refine lt_of_le_of_lt ?_ (hl.test a ha hu (h.safe hr ht hrt hle hs))
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ N/2))
    (mul_le_mul_of_nonneg_left hz ht)).trans ?_
  unfold cancellation
  rw [← tied_mul, ← tied_mul, ← tied_add]
  apply tied_mono
  intro x hx
  have ht' := hl.strict x hx
  rw [h.split, lin_add, lin_smul, lin_smul] at ht' ⊢
  have hh := Y.pair_point ht h.beta
    (Y.trial_order (hr.trans hle) ht hr h.circle hrt hle) (lin e x) (lin u x) ht'
  rw [← sign_mul_self' (lin e x), h.pair x hx] at hh
  rw [lin_add,lin_smul,lin_smul]
  linarith only [hh]

/-- Only the two endpoints of the tilt interval need checking. -/
lemma Tilt.exclude {L R T : ℝ} (h : Tilt k v e u N α β) (hl : Low k v y)
    (hb : Band k δ η) (hz : z ≤ cancellation k e u) (hz' : 0 ≤ z)
    (hr : 0 ≤ r) (hrt : r^2+t^2=1) (hRT : R^2+T^2=1) (hT : 0 ≤ T)
    (hle : r ≤ α) (hrR : r ≤ R) (hL : L ≤ N) (hs : Limited k e r)
    (hh : 0 ≤ tiltCoeff δ η r) (hh' : 0 ≤ tiltCoeff δ η R)
    (h₁ : y ≤ L/2 * tiltCoeff δ η r + t*z)
    (h₂ : y ≤ L/2 * tiltCoeff δ η R + T*z) : False := by
  have h₁' := h₁.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL (by norm_num : (0:ℝ) ≤ 2)) hh) _)
  have h₂' := h₂.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL (by norm_num : (0:ℝ) ≤ 2)) hh') _)
  rcases lt_or_ge α R with ha|ha
  · have he := h.bound hl hb hz (hr.trans hle) h.beta.le h.circle le_rfl
      (fun x hx => (hs x hx).trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)))
    let A := N/2 * (1-δ/2+η/2)
    let Y := y + N/2 * (δ/2+η/2)
    have hq : Y ≤ α*A+β*z := by
      apply Halfspace.Y.arc_lower h.beta.le h.circle hrt hRT hle ha hz'
      · unfold Y A; unfold tiltCoeff at h₁'; linarith only [h₁']
      · unfold Y A; unfold tiltCoeff at h₂'; linarith only [h₂']
    unfold Y A at hq
    unfold tiltCoeff at he
    linarith only [hq,he]
  · exact (h.bound hl hb hz (hr.trans hrR) hT hRT ha
      (fun x hx => (hs x hx).trans (mul_le_mul_of_nonneg_right hrR (abs_nonneg _)))).not_ge h₂'

end
end Halfspace.Two.Test
