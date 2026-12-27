import Half.SelExpand

/-! # Checking the two lower bounds on the center for ratio above eight -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma aapos : 0 < (AA:ℝ) := by norm_num [AA]
lemma aa_sq : (AA:ℝ) = (A:ℝ)^2 := by norm_num [A,AA]

structure Bounds (p : Param) (H β : ℝ) : Prop where
  hlo : p.h/A ≤ H
  hhi : H ≤ p.H/A
  blo : p.b/A ≤ β
  bhi : β ≤ p.B/A
  hmin : 200000 ≤ p.h
  hmax : p.H ≤ 550000
  bmin : 40000 ≤ p.b
  bmax : p.B ≤ 330000
  last : (p.last = 620 ∧ p.B ≤ 280000) ∨ p.last = 640

variable {p : Param} {H β t R : ℝ} {r l d low : ℕ}

def wCode (p : Param) (r : ℕ) := ceilQ (2*(Nat.sqrt (p.H^2-p.b^2)+1)*r) A
def lossCode (p : Param) (r low : ℕ) :=
  ceilQ (6*p.H^2*r^2) AA + ceilQ (4*p.H*r^3) (A*low) + ceilQ (pow4 r) (low^2)
def baseCode (l d : ℕ) := (d+12*(7*d/12+1))*AA*AA/(d*AA-l*l)

lemma w_code (hd : Bounds p H β) (hb : 0 < β) (hh : β ≤ H)
    (hr : R ≤ r/A) (hr' : 0 ≤ R) :
    2*√(H^2-β^2)*R ≤ (wCode p r:ℝ)/A := by
  have ha := apos
  have h₀ := hb.trans_le hh
  have hs : √(H^2-β^2) ≤ ((Nat.sqrt (p.H^2-p.b^2)+1:ℕ):ℝ)/A := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have hu := (up_root (p.H^2-p.b^2)).le
    rw [cast_cut,Nat.cast_pow,Nat.cast_pow] at hu
    have hc := (le_max_left _ _).trans hu
    refine (sub_le_sub (pow_le_pow_left₀ h₀.le hd.hhi 2)
      (pow_le_pow_left₀ (by positivity) hd.blo 2)).trans ?_
    rw [div_pow,div_pow,← sub_div,div_pow,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right hc (sq_nonneg _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hr hr' (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) ha.le)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma loss_code_upper (hd : Bounds p H β) (hh : 0 ≤ H)
    (hr : R ≤ r/A) (hr' : 0 ≤ R) (ht : (low:ℝ)/A ≤ t) (hl : 0 < low) :
    6*H^2*R^2 + 4*H*R^3/t + R^4/t^2 ≤ (lossCode p r low:ℝ)/AA := by
  have ha := apos
  have hu := hd.hhi
  have hw : 0 < (low:ℝ)/A := by positivity
  have hm := aapos
  unfold lossCode
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) hm.le)
    refine le_trans (b := 6*((p.H:ℝ)/A)^2*((r:ℝ)/A)^2) (by gcongr) (le_of_eq ?_)
    push_cast
    rw [aa_sq]
    ring
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) hm.le)
    refine le_trans (b := 4*((p.H:ℝ)/A)*((r:ℝ)/A)^3/(low/A)) (by gcongr) (le_of_eq ?_)
    push_cast
    rw [aa_sq]
    field_simp
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) hm.le)
    refine le_trans (b := ((r:ℝ)/A)^4/(low/A)^2) (by gcongr) (le_of_eq ?_)
    unfold pow4 sq
    push_cast
    rw [aa_sq]
    field_simp

lemma base_code (hl : (l:ℝ)/A ≤ R) (ht : 0 < t) (he : R^2 = d-t^2) :
    (baseCode l d:ℝ)/AA ≤ ((d+12*(7*d/12+1):ℕ):ℝ)/t^2 := by
  have ha := apos
  have hm := aapos
  have hh : t^2*(AA:ℝ) ≤ (d:ℝ)*AA-l*l := by
    have h := pow_le_pow_left₀ (by positivity) hl 2
    rw [div_pow,div_le_iff₀ (by positivity),he] at h
    rw [aa_sq]
    linarith only [h]
  have hp : 0 < (d:ℝ)*AA-l*l := (by positivity : 0 < t^2*(AA:ℝ)).trans_le hh
  have h₁ : l*l ≤ d*AA := by exact_mod_cast sub_nonneg.mp hp.le
  refine (div_le_div_of_nonneg_right (down_le _ _) hm.le).trans ?_
  rw [Nat.cast_sub h₁,Nat.cast_mul d,Nat.cast_mul l,Nat.cast_mul,Nat.cast_mul]
  field_simp
  rw [div_le_one (by linarith only [hp] : 0 < (AA:ℝ)*d-(l:ℝ)^2)]
  linarith only [hh]

lemma root_sub {base loss w : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (h : (base:ℝ)/AA ≤ u^2 + 2*(w/A)*u + loss/AA) :
    ((Nat.sqrt (base+w*w-loss)-w:ℕ):ℝ)/A ≤ u := by
  have ha := apos
  rw [cast_cut,div_le_iff₀ ha]
  apply max_le _ (by positivity)
  rw [sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (by positivity)
  refine (down_root _).trans ?_
  rw [cast_cut,Nat.cast_add,Nat.cast_mul]
  apply max_le _ (sq_nonneg _)
  rw [aa_sq] at h
  field_simp at h
  linarith only [h]

end
end Halfspace.Two.Sel.Middle
