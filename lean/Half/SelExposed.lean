import Half.SelOptimizer

/-! # The fourth moment after exposing the first coordinate -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section

variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {H β : ℝ}

lemma exposed_fourth (ha : Path.Normalized a H β) (i : Fin n) (hi : a i = H)
    {j s v : ℝ} (hj : vec k i = j) (hs : 0 < s) (hm : mass k - j^2 ≤ s)
    (hv : v ≤ score a k) :
    H^4 + (max (v-j*H) 0)^4/s^3 ≤ β^2 := by
  let c := Function.update a i 0
  let l := Function.update k i 0
  have hv' (t : Fin n) : vec l t = if t = i then 0 else vec k t := by
    by_cases h : t = i <;> simp [l,h,vec]
  have hc (t : Fin n) : c t = if t = i then 0 else a t := by
    by_cases h : t = i <;> simp [c,h]
  have he : score c l = score a k - j*H := by
    have h (t : Fin n) : c t*vec l t = a t*vec k t - if t = i then j*H else 0 := by
      rw [hc,hv']
      split
      next ht => rw [ht,hj,hi]; ring
      ring
    simp only [score,dot,h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  have hd : mass l = mass k - j^2 := by
    have h (t : Fin n) : vec l t^2 = vec k t^2 - if t = i then j^2 else 0 := by
      rw [hv']
      split
      next ht => rw [ht,hj]; ring
      ring
    simp only [mass,dot_self_eq,h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  have hb : beta c = β^2 - H^4 := by
    have h (t : Fin n) : c t^4 = a t^4 - if t = i then H^4 else 0 := by
      rw [hc]
      split
      next ht => rw [ht,hi]; ring
      ring
    rw [← ha.moment]
    simp only [beta,h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  have hu : max (v-j*H) 0 ≤ |score c l| :=
    max_le (by rw [he]; exact (sub_le_sub hv le_rfl).trans (le_abs_self _)) (abs_nonneg _)
  have h₀ : 0 ≤ beta c := sum_nonneg (fun t _ => by positivity)
  rw [add_comm,← le_sub_iff_add_le,← hb,div_le_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ (le_max_right _ _) hu 4
  rw [Even.pow_abs (by decide : Even 4)] at hh
  exact hh.trans ((score_fourth c l).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mass_nonneg _) (hd.trans_le hm) 3) h₀))

def lowerX (p : Param) (s j low y : ℕ) :=
  clip (low*y/(s*A+j*(y+1))) p.h p.H

def upperX (p : Param) (s j low y : ℕ) :=
  clip (ceilQ (low*(y+1)) (s*A+j*y)) p.h p.H

lemma clip_bracket {p : Param} {s j low : ℕ} (hs : 0 < s)
    {y : ℝ} (hl : (cubeRoot j:ℝ)/A ≤ y) (hu : y ≤ ((cubeRoot j+1:ℕ):ℝ)/A) :
    let t := optimum low j s y p.h p.H
    (lowerX p s j low (cubeRoot j):ℝ) ≤ t ∧ t ≤ (upperX p s j low (cubeRoot j):ℝ) := by
  have ha := apos
  have hy : 0 ≤ y := (by positivity : 0 ≤ (cubeRoot j:ℝ)/A).trans hl
  have hs' : 0 < (s:ℝ) := by positivity
  simp only [lowerX,upperX,clip,optimum,Nat.cast_min,Nat.cast_max]
  constructor
  · apply min_le_min le_rfl
    apply max_le_max le_rfl
    refine (down_le _ _).trans ?_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ ha] at hl
    rw [le_div_iff₀ ha] at hu
    linarith only [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (low:ℝ)*s by positivity),mul_le_mul_of_nonneg_left
      (hl.trans hu) (show 0 ≤ (low:ℝ)*j*y by positivity)]
  · apply min_le_min le_rfl
    apply max_le_max le_rfl
    refine le_trans ?_ (le_up _ _)
    rw [Nat.cast_add (s*A),Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ ha] at hl
    rw [le_div_iff₀ ha] at hu
    linarith only [mul_le_mul_of_nonneg_left hu
      (show 0 ≤ (low:ℝ)*s by positivity),mul_le_mul_of_nonneg_left
      (hl.trans hu) (show 0 ≤ (low:ℝ)*j*y by positivity)]

end
end Halfspace.Two.Sel.Middle
