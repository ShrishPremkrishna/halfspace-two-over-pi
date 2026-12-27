import Half.SelLines

/-! # Quadratic profits and radial allowances, including integer rounding -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

def reach (l : ℕ) := Nat.sqrt (L^2-l^2)+1
def roomHi (l : ℕ) := ceilQ (cH*(L^2-l^2)) AA
def roomLo (l : ℕ) := cL*(L^2-l^2)/AA
def allowance (l : ℕ) := Path.room 1.06 ((l:ℝ)/A)

lemma c_bounds : (cL:ℝ)/A ≤ π^2/2 ∧ π^2/2 ≤ (cH:ℝ)/A := by
  norm_num [cL,cH,A]
  constructor <;> nlinarith [pi_gt_d20,pi_lt_d20]

lemma radial_sq {l : ℕ} (hl : l ≤ L) :
    ((L^2-l^2:ℕ):ℝ)/AA = 1.06^2-((l:ℝ)/A)^2 := by
  rw [Nat.cast_sub (Nat.pow_le_pow_left hl 2),Nat.cast_pow,Nat.cast_pow,aa_sq,sub_div,← div_pow,← div_pow]
  norm_num [A,L]

lemma room_bounds {l : ℕ} (hl : l ≤ L) :
    (roomLo l:ℝ)/A ≤ allowance l ∧ allowance l ≤ (roomHi l:ℝ)/A := by
  have ha := apos
  have he := aapos
  have hc : 0 < (cH:ℝ) := by norm_num [cH]
  unfold allowance Path.room
  rw [← radial_sq hl]
  constructor
  · refine (div_le_div_of_nonneg_right (down_le _ _) ha.le).trans ?_
    rw [Nat.cast_mul]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right c_bounds.1 (by positivity))
  · refine le_trans (mul_le_mul_of_nonneg_right c_bounds.2 (by positivity)) ?_
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) ha.le)
    rw [Nat.cast_mul]
    ring

lemma roomLo_pos {l : ℕ} (hl : l < L) : 0 < roomLo l := by
  have h : l ≤ 1059999 := by unfold L at hl; omega
  have hh := Nat.pow_le_pow_left h 2
  have he : 2119999 ≤ L^2-l^2 := by unfold L; omega
  exact (by decide : 0 < cL*2119999/AA).trans_le (Nat.div_le_div_right
    (Nat.mul_le_mul_left cL he))

lemma reach_bound {l : ℕ} {x : ℝ} (hl : l ≤ L)
    (hx : x^2 ≤ 1.06^2-((l:ℝ)/A)^2) : |x| ≤ (reach l:ℝ)/A := by
  have ha := apos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine hx.trans ?_
  rw [← radial_sq hl,aa_sq,div_pow,reach,Nat.cast_add,Nat.cast_one]
  exact div_le_div_of_nonneg_right (up_root _).le (sq_nonneg _)

lemma profit_raw {v lim c : ℕ} {x : ℝ} (hc : 0 < c) (hx : x ≤ lim) :
    (v:ℝ)*A*x-c*x^2 ≤ (profit v lim c:ℝ)*AA := by
  let t := min lim (v*A/(2*c))
  let r := v*A-2*c*t
  have hh : 2*c*t ≤ v*A := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2*c)).mp (min_le_right _ _)
  have h₁ : (r:ℝ) = v*(A:ℝ)-2*c*t := by
    unfold r
    rw [Nat.cast_sub hh]
    push_cast
    rfl
  have h₂ : ((c*t*t+lim*r:ℕ):ℝ) ≤ (profit v lim c:ℝ)*AA :=
    (div_le_iff₀ aapos).mp (le_up _ _)
  push_cast at h₂
  have h₃ := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) r)
  rw [h₁] at h₂ h₃
  linarith only [h₂,h₃,mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (sq_nonneg (x-t))]

lemma profit_bound {v lim c : ℕ} {x z C : ℝ} (hc : 0 < c)
    (hz : |z| ≤ (v:ℝ)/A) (hx : |x| ≤ (lim:ℝ)/A) (hC : (c:ℝ)/A ≤ C) :
    z*x-C*x^2 ≤ (profit v lim c:ℝ)/A := by
  have ha := apos
  have h := profit_raw (v := v) hc ((le_div_iff₀ ha).mp hx)
  rw [aa_sq] at h
  refine le_trans (sub_le_sub ((le_abs_self (z*x)).trans (show |z*x| ≤ (v:ℝ)/A* |x| from by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)))
    (mul_le_mul_of_nonneg_right hC (sq_nonneg x))) ?_
  rw [← sq_abs x]
  field_simp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  linarith only [h]

end
end Halfspace.Two.Sel.Middle
