import Half.SelRect

/-! # Rounding and interpolation at the two adjacent kernel knots -/

namespace Halfspace.Two.Sel.Middle
noncomputable section
variable {p : Param} {H β x c : ℝ} {i k t : ℕ}

def knotArg (p : Param) (left : Bool) (k i : ℕ) :=
  if left then k*50000-ceilQ (p.B*(i+1)*grid) A else k*50000+p.b*i*grid/A

lemma knot_min (hd : Bounds p H β) (left : Bool) (hk : 14 ≤ k) (hi : i < 212) :
    350200 ≤ knotArg p left k i := by
  have h := Nat.mul_le_mul hd.bmax (show i+1 ≤ 212 by omega)
  unfold knotArg
  split
  · unfold ceilQ grid A
    omega
  exact le_add_right (by omega)

lemma knot_lower (hd : Bounds p H β) (left : Bool) (hk : 14 ≤ k) (hi : i < 212)
    (hx : offsetAt i ≤ x) (hx' : x ≤ offsetAt (i+1)) :
    (knotArg p left k i:ℝ)/A ≤ travel left (k/20) (β*x) := by
  have ha := apos
  have hb := hd.blo
  have hβ : 0 ≤ β := le_trans (by positivity) hb
  cases left
  · have ht := mul_le_mul hb hx (by unfold offsetAt; positivity) hβ
    have hu := down_le (p.b*i*grid) A
    simp only [travel,knotArg,Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_mul]
    norm_num [offsetAt,A,grid] at ht hu ⊢
    linarith only [ht,hu]
  · have ht := mul_le_mul hd.bhi hx' (le_trans (by unfold offsetAt; positivity) hx)
      (by positivity)
    have hu := le_up (p.B*(i+1)*grid) A
    have h := knot_min hd true hk hi
    simp only [knotArg,↓reduceIte] at h
    have he : ceilQ (p.B*(i+1)*grid) A ≤ k*50000 := by omega
    simp only [travel,knotArg,↓reduceIte,Nat.cast_sub he,Nat.cast_mul]
    norm_num [offsetAt,A,grid] at ht hu ⊢
    linarith only [ht,hu]

lemma knot_bound (hd : Bounds p H β) (left : Bool) (hk : 14 ≤ k) (hi : i < 212)
    (hx : offsetAt i ≤ x) (hx' : x ≤ offsetAt (i+1)) :
    0 < travel left (k/20) (β*x) ∧
    kernel Sel.weight 2.8 (travel left (k/20) (β*x)) ≤ (rectWeight p left k i:ℝ)/Q := by
  have h := knot_min hd left hk hi
  have h₁ := knot_lower hd left hk hi hx hx'
  have h₂ : 0 < knotArg p left k i := by omega
  have hA := apos
  exact ⟨lt_of_lt_of_le (by positivity) h₁,
    kernel_up (knotArg p left k i) (by unfold T; omega) h₁⟩

def loFrac (t : ℕ) : ℝ := ((10-t%10:ℕ):ℝ)/10
def hiFrac (t : ℕ) : ℝ := ((t%10:ℕ):ℝ)/10

lemma frac_sum (t : ℕ) : loFrac t + hiFrac t = 1 := by
  rw [loFrac,hiFrac,← add_div,← Nat.cast_add,show 10-t%10+t%10 = 10 by omega]
  norm_num

lemma frac_center (t : ℕ) :
    loFrac t*(((t/10:ℕ):ℝ)/20)+hiFrac t*(((t/10+1:ℕ):ℝ)/20) = spacing*t := by
  have he : (t:ℝ) = 10*((t/10:ℕ):ℝ)+((t%10:ℕ):ℝ) := by
    exact_mod_cast (show t = 10*(t/10)+t%10 by omega)
  rw [loFrac,hiFrac,Nat.cast_sub (by omega : t%10 ≤ 10),Nat.cast_add]
  norm_num [spacing,grid,A]
  linarith only [he]

lemma knot_chord (hd : Bounds p H β) (left : Bool) (ht : 140 ≤ t)
    (hc : spacing*t ≤ β*c) (hi : i < 212)
    (hx : offsetAt i ≤ x) (hx' : x ≤ offsetAt (i+1)) :
    kernel Sel.weight 2.8 (β * travel left c x) ≤
      loFrac t*((rectWeight p left (t/10) i:ℝ)/Q) +
      hiFrac t*((rectWeight p left (t/10+1) i:ℝ)/Q) := by
  obtain ⟨ha,ha'⟩ := knot_bound hd left (by omega : 14 ≤ t/10) hi hx hx'
  obtain ⟨hb,hb'⟩ := knot_bound hd left (by omega : 14 ≤ t/10+1) hi hx hx'
  have hu : 0 ≤ loFrac t := by unfold loFrac; positivity
  have hv : 0 ≤ hiFrac t := by unfold hiFrac; positivity
  have he := frac_sum t
  refine le_trans ?_ ((kernel_chord ha hb hu hv he).trans
    (add_le_add (mul_le_mul_of_nonneg_left ha' hu) (mul_le_mul_of_nonneg_left hb' hv)))
  unfold kernel
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply weight_anti
  · apply div_pos _ (by norm_num)
    rcases hu.eq_or_lt with h|h
    · have : 0 < hiFrac t := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu ha.le) (mul_pos this hb)
    exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg hv hb.le)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := congrArg (fun v => v*(β*x)) he
  cases left <;> simp only [travel,Bool.false_eq_true,↓reduceIte] <;>
    linarith only [h,frac_center t,hc]

end
end Halfspace.Two.Sel.Middle
