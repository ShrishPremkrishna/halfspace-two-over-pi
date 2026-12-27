import Half.SelFace

/-! # Upper bounds on the constant part of a directional projection -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma fold_lines {α : Type} {P : α → Prop} {f : α → Line → α}
    (ls : List Line) (h : ∀ w ∈ ls, ∀ v, P v → P (f v w)) (v : α) (hv : P v) :
    P (ls.foldl f v) := by
  induction ls generalizing v with
  | nil => exact hv
  | cons w ws ih =>
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _ (h w List.mem_cons_self v hv)

lemma product_ceil {k high : ℕ} {t : ℝ} (hu : t ≤ (high:ℝ)/A) :
    (k:ℝ)/A*t ≤ (ceilQ (k*high) A:ℝ)/A := by
  have ha := apos
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k:ℝ)/A)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) ha.le)
  rw [Nat.cast_mul]
  ring

lemma product_floor {k low : ℕ} {t : ℝ} (hl : (low:ℝ)/A ≤ t) :
    ((k*low/A:ℕ):ℝ)/A ≤ (k:ℝ)/A*t := by
  have ha := apos
  refine (div_le_div_of_nonneg_right (down_le _ _) ha.le).trans ?_
  rw [Nat.cast_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl (by positivity))

namespace Face
variable {l m high : ℕ} {q t x loss : ℝ} (h : Face l m q t x loss)
include h

lemma cap_initial (hu : t ≤ (high:ℝ)/A) :
    q ≤ ((A/2+ceilQ (high*reach l) (m*A):ℕ):ℝ)/A := by
  have ha := apos
  have hm : 0 < (m:ℝ) := by exact_mod_cast h.mass
  rw [Nat.cast_add,add_div,show ((A/2:ℕ):ℝ)/A = 1/2 by norm_num [A]]
  have hh : -(t*x/m) ≤ t* |x|/m := by
    rw [← neg_div,← mul_neg]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_abs x) h.pos) hm.le
  have h₁ := mul_le_mul hu h.window (abs_nonneg x) (by positivity)
  refine le_trans (b := 1/2 + t* |x|/m) (by linarith only [hh,h.half]) ?_
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right h₁ hm.le).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) ha.le)
  push_cast
  field_simp

lemma cap_line (hu : t ≤ (high:ℝ)/A) {w : Line} (hw : w ∈ lines) (hk : 0 < w.k) :
    q ≤ (ceilQ ((roomHi l+profit (ceilQ (w.k*high) A) (reach l) cL+m*w.c)*A) (m*w.k):ℝ)/A := by
  have ha := apos
  have hm : 0 < (m:ℝ) := by exact_mod_cast h.mass
  have hk' : 0 < (w.k:ℝ) := by positivity
  have ht := h.pos
  have h₁ := h.line w hw
  have h₂ := h.room.trans (room_bounds h.radial.le).2
  have h₃ := profit_bound (by decide : 0 < cL)
    (show |-(w.k/A*t)| ≤ (ceilQ (w.k*high) A:ℝ)/A by
      rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (w.k:ℝ)/A*t)]
      exact product_ceil hu) h.window c_bounds.1
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) ha.le)
  push_cast
  field_simp at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem cap_bound (hu : t ≤ (high:ℝ)/A) :
    q ≤ (cap lines l high m:ℝ)/A := by
  unfold cap
  dsimp only
  refine fold_lines (P := fun v : ℕ => q ≤ (v:ℝ)/A) lines ?_ _ (h.cap_initial hu)
  intro w hw v hv
  split
  · exact hv
  next hk =>
    rw [Nat.cast_min,← min_div_div_right apos.le]
    exact le_min hv (h.cap_line hu hw (Nat.pos_of_ne_zero (by simpa using hk)))

end Face
end
end Halfspace.Two.Sel.Middle
