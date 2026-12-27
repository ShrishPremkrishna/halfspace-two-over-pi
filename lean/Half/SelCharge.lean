import Half.SelQuant

/-! # The common slope six in the incident charges -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

def signedLine (l p y X m : ℕ) (w : Line) : ℤ :=
  ((m*(w.k*p/A):ℕ):ℤ) -
    ((m*(w.k+w.c)+profit (discrepancy w.k y X) (reach l) (cL/2):ℕ):ℤ)

def bestLine (l p y X m : ℕ) :=
  lines.foldl (fun best w => max best (signedLine l p y X m w)) (-(100000000:ℤ))

namespace Face
variable {l p y X m : ℕ} {q t x loss : ℝ} (h : Face l m q t x loss)
include h

lemma nonneg : 0 ≤ loss := by
  have he := h.line ⟨0,0⟩ List.mem_cons_self
  simpa only [Nat.cast_zero,zero_div,zero_mul,sub_zero,mul_zero,add_zero] using he

lemma charge_init : (-100000000:ℝ)/A + 6*x ≤ loss+π^2/4*x^2 := by
  have hh : reach l ≤ 1100000 := by
    have h₁ := Nat.sqrt_le (L^2-l^2)
    have h₂ : Nat.sqrt (L^2-l^2)*Nat.sqrt (L^2-l^2) ≤ 1060000^2 :=
      h₁.trans (Nat.sub_le _ _)
    unfold reach
    nlinarith
  have hx := (le_abs_self x).trans (h.window.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) apos.le))
  norm_num [A] at hx ⊢
  linarith only [hx,h.nonneg,show 0 ≤ π^2*x^2 by positivity]

lemma lower_line (hp : (p:ℝ)/A-1 ≤ q) (hy : (y:ℝ)/A ≤ t) (hX : t ≤ (X:ℝ)/A)
    (w : Line) (hw : w ∈ lines) :
    (signedLine l p y X m w:ℝ)/A + 6*x ≤ loss+π^2/4*x^2 := by
  have ha := apos
  have hc : ((cL/2:ℕ):ℝ)/A ≤ π^2/4 := by
    have hh := c_bounds.1
    norm_num [cL,A] at hh ⊢
    linarith only [hh]
  have h₁ := profit_bound (by decide : 0 < cL/2) (disc_bound w.k hy hX) h.window hc
  have h₂ := h.line w hw
  have h₃ := product_floor (k := w.k) (low := p) (t := q+1) (by linarith only [hp])
  rw [signedLine,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,
    Nat.cast_add,Nat.cast_mul,Nat.cast_add]
  simp only [sub_div,add_div,mul_div_assoc] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) m)]

lemma best_bound (hp : (p:ℝ)/A-1 ≤ q) (hy : (y:ℝ)/A ≤ t) (hX : t ≤ (X:ℝ)/A) :
    (bestLine l p y X m:ℝ)/A + 6*x ≤ loss+π^2/4*x^2 := by
  refine fold_lines (P := fun v : ℤ => (v:ℝ)/A + 6*x ≤ loss+π^2/4*x^2)
    lines ?_ (-(100000000:ℤ)) ?_
  · intro w hw b hb
    simp only [Int.cast_max,← max_div_div_right apos.le,← max_add_add_right]
    exact max_le hb (h.lower_line hp hy hX w hw)
  · push_cast
    exact h.charge_init

theorem charge_bound (hp : (p:ℝ)/A-1 ≤ q) (hy : (y:ℝ)/A ≤ t) (hX : t ≤ (X:ℝ)/A) :
    (charge lines l p y X m:ℝ)/A*allowance l + 6*x ≤ loss+π^2/4*x^2 :=
  (add_le_add (normalized_charge h.radial (bestLine l p y X m)) le_rfl).trans
    (h.best_bound hp hy hX)

end Face
end
end Halfspace.Two.Sel.Middle
