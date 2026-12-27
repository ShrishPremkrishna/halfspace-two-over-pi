import Half.LonePoly

/-! # Apply the coefficient checks on closed intervals -/
namespace Halfspace.Two.Lone
open Lean.Grind.CommRing Halfspace.Two.Poly
noncomputable section

def Pass (m Q num den l h : ℝ) := ∀ c A F : ℝ, l ≤ 100*c → 100*c ≤ h →
  0 ≤ A → 0 ≤ F → 0 < A+F →
  ∃ W : ℝ, 0 < W ∧ 0 < gap m Q num den (W*c) W A (A+F)

def env (x s t u v : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => s
  | 2 => t
  | 3 => u
  | _ => v

lemma box_sound {m Q num den : Expr} {l h : ℕ}
    (hb : check (box m Q num den l h) = true)
    (hl : l < h) {x : ℝ} (hx : 0 ≤ x) {M q a b : ℝ}
    (he : ∀ s t u v, let f := env x s t u v
      m.denoteF f = M ∧ Q.denoteF f = q ∧ num.denoteF f = a ∧ den.denoteF f = b) :
    Pass M q a b l h := by
  intro c A F hc hc' hA hF hZ
  let s := h-100*c
  let t := 100*c-l
  have hs : 0 ≤ s := sub_nonneg.mpr hc'
  have ht : 0 ≤ t := sub_nonneg.mpr hc
  have hp : 0 < s+t := by
    have : (l:ℝ) < h := by exact_mod_cast hl
    unfold s t; linarith
  let f := env x s t A F
  have hf : ∀ i, 0 ≤ f i := by
    rintro (_|_|_|_|i)
    · exact hx
    · exact hs
    · exact ht
    · exact hA
    · exact hF
  obtain ⟨hm,hq,ha,hd⟩ := he s t A F
  have H := sound _ hb f hf
  rw [box, eval_sub, eval_expression] at H
  have hw : (l:ℝ)*s+h*t = 100*(s+t)*c := by unfold s t; ring
  change 0 ≤ gap (m.denoteF f) (Q.denoteF f) (num.denoteF f) (den.denoteF f)
    (l*s+h*t) (100*(s+t)) A (A+F) - (s+t)^6*(A+F)^3 at H
  unfold f at H
  rw [hm,hq,ha,hd,hw] at H
  exact ⟨100*(s+t),by positivity,lt_of_lt_of_le (by positivity) (sub_nonneg.mp H)⟩

def numR (m : ℝ) := ((8*m+4)*(2*m+5)-8*(8*m+4)+(2*m+9))*(m+2)
def denR (m : ℝ) := (8*m+4)*(2*m+5)*m

lemma tail_pass {m : ℝ} (hm : 12 ≤ m) {l h : ℕ} (hl : l < h)
    (hb : check (tail l h) = true) :
    Pass m 4 (100000*numR m) (denR m) l h := by
  unfold tail at hb
  apply box_sound hb hl (sub_nonneg.mpr hm)
  intro s t u v
  let w := 12 + (m-12)
  change w = m ∧ (4:ℝ) = 4 ∧ 100000*((8*w+4)*(2*w+5)-8*(8*w+4)+(2*w+9))*(w+2) = 100000*numR m ∧ denR w = denR m
  unfold w
  rw [show 12+(m-12) = m by ring]
  exact ⟨rfl,rfl,by unfold numR; ring,rfl⟩

lemma fixed_pass {m Q R h : ℕ} (hh : 0 < h)
    (hb : check (fixed m Q R h) = true) :
    Pass m Q (141422*R) 1000 0 h := by
  unfold fixed at hb
  rw [← Nat.cast_zero (R := ℝ)]
  apply box_sound hb hh (le_refl 0)
  intro s t u v
  exact ⟨rfl,rfl,rfl,rfl⟩

end
end Halfspace.Two.Lone
