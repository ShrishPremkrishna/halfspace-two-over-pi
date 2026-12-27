import Half.SelSine

/-! # Directed weight table on the open band -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma qpos : 0 < (Q:ℝ) := by norm_num [Q]
lemma apos : 0 < (A:ℝ) := by norm_num [A]
lemma pil_pos : 0 < (piL:ℝ) := by norm_num [piL]
lemma pih_pos : 0 < (piH:ℝ) := by norm_num [piH]

lemma sine_up (i : ℕ) (hi : i ≤ 10000) :
    sin (π*i/10000) ≤ ((sine i+10000:ℕ):ℝ)/D := by
  push_cast
  rw [add_div]
  linarith only [(abs_le.mp (sine_bound i hi)).1]

lemma sine_lo (i : ℕ) (hi : i ≤ 10000) :
    ((sine i-10000:ℕ):ℝ)/D ≤ sin (π*i/10000) := by
  have hd := dpos
  rw [cast_cut,div_le_iff₀ hd]
  push_cast
  apply max_le
  · have h := (abs_le.mp (sine_bound i hi)).2
    rw [sub_le_iff_le_add,← sub_le_iff_le_add',← sub_div,div_le_iff₀ hd] at h
    exact h
  · have h : (i:ℝ) ≤ 10000 := by exact_mod_cast hi
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])) hd.le

lemma sine_lo_pos (i : ℕ) (hi : 0 < i) (hu : i < 10000) :
    0 < ((sine i-10000:ℕ):ℝ)/D := by
  have h₁ : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have h₂ : (i:ℝ) ≤ 9999 := by exact_mod_cast (show i ≤ 9999 by omega)
  have h := (band_sin (show (i:ℝ)/10000 ∈ Set.Ioo (0:ℝ) 1 from
    ⟨by positivity,by linarith⟩)).1
  rw [← mul_div_assoc π] at h
  have hh := sine_up i hu.le
  have e : 10000 < (sine i:ℝ) := by
    push_cast at hh
    norm_num [D] at hh
    nlinarith only [h,hh,mul_le_mul (show 1/10000 ≤ (i:ℝ)/10000 by linarith)
      (show 1/10000 ≤ 1-(i:ℝ)/10000 by linarith) (by norm_num) (by positivity)]
  rw [cast_cut]
  have hd := dpos
  exact div_pos (lt_max_of_lt_left (sub_pos.mpr (by exact_mod_cast e))) hd

def numeratorCode (i : ℕ) :=
  let a := 2*D*(10000-i)/10000
  if i ≤ 5000 then a + ceilQ (D*(sine (2*i)+10000)) piL
  else a - D*(sine (2*i-10000)-10000)/piH

lemma num_scale (i : ℕ) (hi : i ≤ 10000) :
    ((2*D*(10000-i)/10000:ℕ):ℝ)/D = 2*(1-(i:ℝ)/10000) := by
  rw [show 2*D*(10000-i)/10000 = 2000000000000000*(10000-i) by
    unfold D; omega,Nat.cast_mul,Nat.cast_sub hi]
  norm_num [D]
  ring

lemma numerator_code (i : ℕ) (hi : i ≤ 10000) :
    2*(1-(i:ℝ)/10000)+sin (2*π*(i/10000:ℝ))/π ≤ (numeratorCode i:ℝ)/D := by
  have hd := dpos
  unfold numeratorCode
  dsimp only
  split
  next hl =>
    rw [Nat.cast_add,add_div,num_scale i hi,add_le_add_iff_left]
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) hd.le)
    rw [show 2*π*((i:ℝ)/10000) = π*((2*i:ℕ):ℝ)/10000 by push_cast; ring,
      Nat.cast_mul D]
    have hp := pil_pos
    refine le_trans (div_le_div₀ (by positivity) (sine_up (2*i) (by omega))
      (by positivity) pi_bounds.1) ?_
    exact le_of_eq (by field_simp)
  next hl =>
    rw [cast_cut,le_div_iff₀ hd]
    apply le_max_of_le_left
    have hh := div_le_div₀
      (show 0 ≤ sin (π*((2*i-10000:ℕ):ℝ)/10000) from
        (show 0 ≤ ((sine (2*i-10000)-10000:ℕ):ℝ)/D by positivity).trans
          (sine_lo _ (by omega))) (sine_lo (2*i-10000) (by omega)) pi_pos pi_bounds.2
    have he : sin (π*((2*i-10000:ℕ):ℝ)/10000) = -sin (2*π*((i:ℝ)/10000)) := by
      rw [Nat.cast_sub (by omega : 10000 ≤ 2*i)]
      push_cast
      rw [show π*(2*(i:ℝ)-10000)/10000 = 2*π*(i/10000)-π by ring,sin_sub_pi]
    rw [he,neg_div] at hh
    have hp := pih_pos
    rw [show ∀ x : ℝ, x/D/(piH/D) = x/piH from fun x => by field_simp] at hh
    have ha := (div_eq_iff hd.ne').mp (num_scale i hi)
    have hh' := down_le (D*(sine (2*i-10000)-10000)) piH
    rw [Nat.cast_mul,mul_div_assoc] at hh'
    linarith only [ha,hh',mul_le_mul_of_nonneg_left hh hd.le]

theorem baseWeight_up (i : ℕ) (hi : 0 < i) :
    Sel.weight ((i:ℝ)/10000) ≤ (baseWeight i:ℝ)/Q := by
  have hd := dpos
  have hq := qpos
  by_cases hu : i ≥ 10000
  · have hh : ¬(0 < (i:ℝ)/10000 ∧ (i:ℝ)/10000 < 1) := by
      have : 10000 ≤ (i:ℝ) := by exact_mod_cast hu
      intro h
      linarith [h.2]
    rw [Sel.weight,ite_eq_right hh]
    positivity
  have h : (i:ℝ) < 10000 := by exact_mod_cast (show i < 10000 by omega)
  have hp := sine_lo_pos i hi (by omega)
  rw [Sel.weight,ite_eq_left ⟨by positivity,by linarith⟩,baseWeight,ite_eq_right hu]
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) hq.le)
  rw [← mul_div_assoc π, show ∀ x y : ℝ, 2*(x+y/(2*π)) = 2*x+y/π from fun x y => by
    field_simp]
  refine le_trans (div_le_div₀ (by positivity) (numerator_code i (by omega))
    (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le (sine_lo i (by omega)) 2)) ?_
  unfold sq
  simp only [Nat.cast_mul]
  have hs : 0 < ((sine i-10000:ℕ):ℝ) := by rw [lt_div_iff₀ hd,zero_mul] at hp; exact hp
  exact le_of_eq (by field_simp; rfl)

end
end Halfspace.Two.Sel.Middle
