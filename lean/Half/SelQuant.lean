import Half.SelCap

/-! # Signed quantization of the two charges -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma ediv_floor (a b : ℤ) (hb : 0 < b) : ⌊(a:ℝ)/b⌋ = a/b := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
  refine ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',?_⟩
  have hh := Int.emod_add_mul_ediv a b
  have h := Int.emod_lt_of_pos a hb
  have he : a < (a/b+1)*b := by linarith
  exact_mod_cast he

lemma label_mark (q : ℤ) : label q = Path.mark ((q:ℝ)/A) := by
  have ha := apos
  rw [Path.mark,← Int.floor_toNat,show 5*((q:ℝ)/A+1)/3 =
    ((5*(q+A):ℤ):ℝ)/((3*A:ℤ):ℝ) by push_cast; field_simp,
    ediv_floor _ _ (by norm_num [A])]
  rfl

lemma label_out (q : ℤ) : label ((A:ℤ)-q) = Path.mark (1-(q:ℝ)/A) := by
  rw [label_mark,Int.cast_sub,Int.cast_natCast,sub_div,div_self apos.ne']

def denominator (l : ℕ) (v : ℤ) := if v ≥ 0 then roomHi l else roomLo l

lemma normalized_charge {l : ℕ} (hl : l < L) (v : ℤ) :
    ((v*A/(denominator l v):ℤ):ℝ)/A*allowance l ≤ (v:ℝ)/A := by
  have ha := apos
  have hlo : 0 < (roomLo l:ℝ) := by exact_mod_cast roomLo_pos hl
  obtain ⟨h₁,h₂⟩ := room_bounds hl.le
  have hp := (div_pos hlo ha).trans_le h₁
  have hhi : 0 < (roomHi l:ℝ) := by
    have hh := hp.trans_le h₂
    rw [lt_div_iff₀ ha,zero_mul] at hh
    exact hh
  have hd : 0 < (denominator l v:ℝ) := by unfold denominator; split <;> assumption
  have hd' : (0:ℤ) < denominator l v := by exact_mod_cast hd
  have hq : ((v*A/(denominator l v):ℤ):ℝ) ≤ ((v*A:ℤ):ℝ)/((denominator l v:ℤ):ℝ) := by
    rw [← ediv_floor _ _ hd']
    exact Int.floor_le _
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hq
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right ha]
  refine (mul_le_mul_of_nonneg_right hq hp.le).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  unfold denominator
  split
  next h =>
    have h' : 0 ≤ (v:ℝ) := by exact_mod_cast h
    rw [le_div_iff₀ ha] at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ h']
  next h =>
    have h' : (v:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    rw [div_le_iff₀ ha] at h₁
    linarith only [mul_le_mul_of_nonpos_left h₁ h']

lemma abs_diff_cast (a b : ℕ) : (absDiff a b:ℝ) = |(a:ℝ)-b| := by
  rw [absDiff,Nat.cast_add,cast_cut,cast_cut]
  rcases le_total (a:ℝ) b with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
    abs_of_nonneg (sub_nonneg.mpr h),add_zero]

def discrepancy (k y X : ℕ) :=
  max (absDiff (6*A) (k*y/A)) (absDiff (6*A) (ceilQ (k*X) A))

lemma disc_bound (k : ℕ) {t : ℝ} {y X : ℕ}
    (hy : (y:ℝ)/A ≤ t) (hX : t ≤ (X:ℝ)/A) :
    |6-k/A*t| ≤ (discrepancy k y X:ℝ)/A := by
  have ha := apos
  rw [discrepancy,Nat.cast_max,abs_diff_cast,abs_diff_cast,← max_div_div_right ha.le,
    Nat.cast_mul,Nat.cast_ofNat,← abs_of_pos ha,← abs_div,← abs_div,abs_of_pos ha]
  rw [sub_div,sub_div (6*(A:ℝ)),mul_div_cancel_right₀ _ ha.ne']
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    apply le_max_of_le_right
    refine le_trans ?_ (neg_le_abs _)
    linarith only [product_ceil (k := k) hX]
  · apply le_max_of_le_left
    refine le_trans ?_ (le_abs_self _)
    linarith only [product_floor (k := k) hy]

end
end Halfspace.Two.Sel.Middle
