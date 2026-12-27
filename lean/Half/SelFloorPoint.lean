import Half.SelFloorGrid

/-! # The mass-two correction and the complete pointwise floor price -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {H β x : ℝ} {b B U i j z m q : ℕ}

/-- A projection can be used in either orientation. -/
lemma projected_code {k : Fin n → ℤ} (hp : 0 < product a x)
    (hm : 0 < mass k) (he : mass k = m)
    (hi : (i:ℝ)/10000 ≤ |dot (miss a x) (vec k)/mass k|) :
    product a x ≤ dropCost (distSq a x) * ((gUp i:ℝ)/Q)^m := by
  obtain ⟨h,h'⟩ := project_product hp hm
  rw [exp_add,he,exp_natCast_mul] at h'
  rw [he] at h hi
  exact h'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (gUp_project h hi) _) (exp_pos _).le)

def massBell (z m q : ℕ) := floorBell (z*z/A+m*A-2*q)

lemma mass_bell (ha : Path.Normalized a H β) (hz : (z:ℝ)/A ≤ x)
    (hm : (m:ℝ)-2*((q:ℝ)/A) ≤ mass (nearest a x)-2*(x*score a (nearest a x))) :
    dropCost (distSq a x) ≤ (massBell z m q:ℝ)/E := by
  have ha' := apos
  refine le_trans (drop_anti ?_) (floor_bell _)
  rw [cast_cut,← max_div_div_right ha'.le,zero_div]
  apply max_le _ (show 0 ≤ distSq a x from dot_self_nonneg _)
  rw [Nat.cast_add,Nat.cast_mul m,Nat.cast_mul 2,Nat.cast_ofNat,sub_div,add_div,
    mul_div_cancel_right₀ _ ha'.ne',distSq_split ha.unit]
  have hh := div_le_div_of_nonneg_right (down_le (z*z) A) ha'.le
  rw [Nat.cast_mul] at hh
  have hh' : ((z*z/A:ℕ):ℝ)/A ≤ x^2 := by
    refine hh.trans (le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hz 2))
    ring
  unfold score at hm
  rw [mul_div_assoc]
  linarith only [hh',hm]

lemma two_arg {u : ℝ} (hu : u ≤ (q:ℝ)/A) :
    (((2*A-q)*5000/A:ℕ):ℝ)/10000 ≤ |(u-2)/2| := by
  have ha' := apos
  refine (div_le_div_of_nonneg_right (down_le _ _) (by norm_num : (0:ℝ) ≤ 10000)).trans ?_
  rw [Nat.cast_mul,cast_cut,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10000),div_le_iff₀ ha',
    mul_comm _ (5000:ℝ),← le_div_iff₀' (by norm_num : (0:ℝ) < 5000)]
  apply max_le _ (by positivity)
  have hh := mul_le_mul_of_nonneg_right (neg_le_abs ((u-2)/2)) ha'.le
  rw [le_div_iff₀ ha'] at hu
  linarith only [hh,hu]

lemma two_price (e g : ℕ) :
    (e:ℝ)/E*((g:ℝ)/Q)^2 ≤ (ceilQ (e*g*g) (Q*Q):ℝ)/E := by
  have he := epos
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) he.le)
  push_cast
  ring

lemma small_mass_price (ha : Path.Normalized a H β) (hb : 0 < b)
    (hl : (b:ℝ)/1000 ≤ β) (hz : (z:ℝ)/A ≤ x) (hu : β*x ≤ (j:ℝ)/1000)
    (hx : 1/(2*H) < x) (hp : 0 < product a x) (hj : 9*j*j ≤ 8*b*1000) :
    let q := dotUp j b 2
    let g := gUp ((2*A-q)*5000/A)
    product a x ≤ (max ((ceilQ (massBell z 2 q*g*g) (Q*Q)):ℝ)
      (massBell z 4 (dotUp j b 4)):ℝ)/E := by
  have ha' := apos
  have he := epos
  have hx' : 0 ≤ x := (by positivity : 0 ≤ (z:ℝ)/A).trans hz
  dsimp only
  rw [← max_div_div_right he.le]
  rcases (floor_mass ha hx hp).2.1 with h|h
  · let q := dotUp j b 2
    have hq : x*score a (nearest a x) ≤ (q:ℝ)/A := by
      apply fourth_mono (by positivity)
      have ht := dot_project ha hx' hb hl hu (nearest a x)
      rw [h] at ht
      exact ht.trans (by simpa only [Nat.cast_ofNat] using dot_code j b 2 hb)
    have hm : 0 < mass (nearest a x) := by linarith
    have hi : (((2*A-q)*5000/A:ℕ):ℝ)/10000 ≤
        |dot (miss a x) (vec (nearest a x))/mass (nearest a x)| := by
      rw [miss,dot_sub_left,dot_smul_left,← mass,h]
      exact two_arg hq
    have hh := projected_code hp hm (show mass (nearest a x) = ((2:ℕ):ℝ) by simpa using h) hi
    refine le_max_of_le_left (hh.trans (le_trans ?_ (two_price _ _)))
    exact mul_le_mul_of_nonneg_right (mass_bell ha hz (by
      rw [h,Nat.cast_ofNat]; linarith only [hq])) (sq_nonneg _)
  · refine le_max_of_le_right ((le_abs_self _).trans ((gaussian a x).trans (mass_bell ha hz ?_)))
    rw [Nat.cast_ofNat]
    exact dot_four ha hx' hb hl hu hj _ h

theorem floor_point (ha : Path.Normalized a H β) (hH : H ≤ (U:ℝ)/1000)
    (hB : β ≤ (B:ℝ)/1000) (hb : 0 < b) (hl : (b:ℝ)/1000 ≤ β)
    (hx : 1/(2*H) < x) (hi : (i:ℝ)/1000 ≤ β*x) (hj : β*x ≤ ((i+1:ℕ):ℝ)/1000) :
    min (dropCost (1.06^2)) (max (product a x) 0) ≤
      (floorValue (firstCap U B) b B i:ℝ)/E := by
  have he := epos
  by_cases hp : 0 < product a x
  · rw [max_eq_left hp.le]
    have hz := minZ_le ha hH hB hx hp hi
    have h₁ := baseline ha hB hz hi hj
    unfold floorValue
    dsimp only
    split
    · exact h₁
    next h =>
      rw [Nat.cast_min,← min_div_div_right he.le]
      apply le_min h₁
      have h₂ := small_mass_price ha hb hl hz hj hx hp (le_of_not_gt h)
      rw [Nat.cast_max]
      exact (min_le_right _ _).trans h₂
  · rw [max_eq_right (le_of_not_gt hp)]
    exact (min_le_right _ _).trans (by positivity)

end
end Halfspace.Two.Sel.Middle
