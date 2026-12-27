import Half.SelFloorDist

/-! # First positive cell and outward-rounded projection bounds -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma root4_up (m : ℕ) :
    (m:ℝ)+1 ≤ (((Nat.sqrt (Nat.sqrt m)+1:ℕ):ℝ))^4 := by
  have h (n : ℕ) : n+1 ≤ (Nat.sqrt n+1)^2 := by
    rw [pow_two]
    exact Nat.lt_succ_sqrt _
  have e : m+1 ≤ (Nat.sqrt (Nat.sqrt m)+1)^4 := by
    refine (h m).trans ?_
    rw [show 4 = 2*2 by rfl,pow_mul]
    exact Nat.pow_le_pow_left (h _) _
  exact_mod_cast e

def firstCap (H B : ℕ) := min (2*H) (Nat.sqrt (Nat.sqrt (8*B*B*A))+1)

lemma cap_pos {H B : ℕ} (hH : 200 ≤ H) (hB : 40 ≤ B) : 40 ≤ firstCap H B := by
  apply le_min (by omega)
  have hl : 39 ≤ Nat.sqrt (Nat.sqrt (8*B*B*A)) := by
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    exact le_trans (by decide : 39*39*(39*39) ≤ 8*40*40*A) (by gcongr)
  omega

variable {n : ℕ} {a : Fin n → ℝ} {H β x : ℝ} {b B U i j : ℕ}

lemma first_pos (ha : Path.Normalized a H β) (hH : H ≤ (U:ℝ)/1000)
    (hB : β ≤ (B:ℝ)/1000) (hx : 1/(2*H) < x) (hp : 0 < product a x) :
    1000 ≤ (firstCap U B:ℝ)*x := by
  have hh := ha.positive.trans_le ha.bounds.2
  have hx₀ := (by positivity : 0 < 1/(2*H)).trans hx
  have h₁ := (div_lt_iff₀ (by positivity : 0 < 2*H)).mp hx
  let k := nearest a x
  obtain ⟨hd,_,hs⟩ := floor_mass ha hx hp
  have hd' : 0 < mass k := by exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hd
  have hq := score_fourth a k
  rw [ha.moment] at hq
  have h₂ : mass k ≤ 16*x^4*((B:ℝ)/1000)^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hd' 3)
    calc
      _ = mass k ^ 4 := by ring
      _ ≤ (2*x*score a k)^4 := pow_le_pow_left₀ hd'.le hs.le 4
      _ = 16*x^4*(score a k)^4 := by ring
      _ ≤ 16*x^4*(((B:ℝ)/1000)^2*mass k^3) := by
        have h := ha.positive
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hq.trans (by gcongr)
      _ = _ := by ring
  unfold firstCap
  rw [Nat.cast_min,min_mul_of_nonneg _ _ hx₀.le]
  apply le_min
  · push_cast
    linarith only [h₁,mul_le_mul_of_nonneg_right hH hx₀.le]
  apply fourth_mono (by positivity)
  rw [mul_pow]
  have hr := root4_up (8*B*B*A)
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,A] at hr ⊢
  have he : 2 ≤ 16*x^4*((B:ℝ)/1000)^2 := hd.trans h₂
  linarith only [he,mul_le_mul_of_nonneg_right hr (pow_nonneg hx₀.le 4),pow_nonneg hx₀.le 4]

lemma dot_code (j b m : ℕ) (hb : 0 < b) :
    ((j:ℝ)/1000)^4/((b:ℝ)/1000)^2*m^3 ≤ ((dotUp j b m:ℝ)/A)^4 := by
  have h : 0 < b*b*A := by unfold A; positivity
  have hr := root4_up (j^4*m^3*A^4/(b*b*A))
  have hu := (down_lt _ _ h).le.trans hr
  rw [div_pow (dotUp j b m:ℝ)]
  refine (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hu (pow_nonneg apos.le 4)))
  push_cast
  norm_num only [A,Nat.cast_ofNat]
  field_simp
  ring

lemma dot_project (ha : Path.Normalized a H β) (hx : 0 ≤ x) (hb : 0 < b)
    (hl : (b:ℝ)/1000 ≤ β) (hu : β*x ≤ (j:ℝ)/1000) (k : Fin n → ℤ) :
    (x*score a k)^4 ≤ ((j:ℝ)/1000)^4/((b:ℝ)/1000)^2*mass k^3 := by
  have hp := ha.positive
  have hm := mass_nonneg k
  have hh := score_fourth a k
  rw [ha.moment] at hh
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hx 4)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ x^4*β^2*β^2 := by gcongr
    _ = (β*x)^4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hu 4

lemma dot_four (ha : Path.Normalized a H β) (hx : 0 ≤ x) (hb : 0 < b)
    (hl : (b:ℝ)/1000 ≤ β) (hu : β*x ≤ (j:ℝ)/1000) (hj : 9*j*j ≤ 8*b*1000)
    (k : Fin n → ℤ) (hd : 4 ≤ mass k) :
    4-2*((dotUp j b 4:ℝ)/A) ≤ mass k-2*(x*score a k) := by
  let q := min ((dotUp j b 4:ℝ)/A) (8/3)
  have hq : 0 ≤ q := by unfold q; positivity
  have hm := mass_nonneg k
  have h : ((j:ℝ)/1000)^4/((b:ℝ)/1000)^2*64 ≤ q^4 := by
    unfold q
    rcases le_total ((dotUp j b 4:ℝ)/A) (8/3) with h|h
    · rw [min_eq_left h]
      simpa only [Nat.cast_ofNat,show (4:ℝ)^3 = 64 by norm_num] using dot_code j b 4 hb
    rw [min_eq_right h]
    have hj' : (9:ℝ)*j*j ≤ 8*b*1000 := by exact_mod_cast hj
    have h' := pow_le_pow_left₀ (by positivity) hj' 2
    field_simp
    linarith only [h']
  have hw := dot_project ha hx hb hl hu k
  refine le_trans (by linarith only [show q ≤ (dotUp j b 4:ℝ)/A from min_le_left _ _])
    (four_mass_gap hd hq (min_le_right _ _) ?_)
  linarith only [hw,mul_le_mul_of_nonneg_left h (pow_nonneg hm 3)]

end
end Halfspace.Two.Sel.Middle
