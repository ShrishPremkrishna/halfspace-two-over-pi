import Half.SelFloorRoots
import Half.SelGUp

/-! # Lower distances on each .001 floor interval -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

def floorBell (v : ℕ) := expo true (E*piL^2*v/(2*A*D^2))

lemma floor_bell (v : ℕ) : dropCost (v/A) ≤ (floorBell v:ℝ)/E := by
  have he := epos
  have hp := pil_pos
  have hd := dpos
  have ha := apos
  refine le_trans (exp_le_exp.mpr ?_) (expo_upper _)
  rw [neg_mul,neg_le_neg_iff]
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) pi_bounds.1 2)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  push_cast
  field_simp

def minZ (a₂ B i : ℕ) := max (1000*A/a₂) (i*A/B)
def distCode (z B i j : ℕ) :=
  if 3*j ≤ 2000 then z*z*(16*A-27*j*j)/(16*A*A)
  else if 3*i ≥ 2000 && j ≤ 1000 then (1000-j)^2*A/(B*B) else 0

variable {n : ℕ} {a : Fin n → ℝ} {H β x : ℝ} {b B U i j z : ℕ}

lemma minZ_le (ha : Path.Normalized a H β) (hH : H ≤ (U:ℝ)/1000)
    (hB : β ≤ (B:ℝ)/1000) (hx : 1/(2*H) < x) (hp : 0 < product a x)
    (hi : (i:ℝ)/1000 ≤ β*x) :
    (minZ (firstCap U B) B i:ℝ)/A ≤ x := by
  have hh := ha.positive.trans_le ha.bounds.2
  have hx₀ := (by positivity : 0 < 1/(2*H)).trans hx
  have h₁ := first_pos ha hH hB hx hp
  have h₂ := hi.trans (mul_le_mul_of_nonneg_right hB hx₀.le)
  have hc : 0 < (firstCap U B:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (firstCap U B:ℝ)*x) hx₀.le
  have hb : 0 < (B:ℝ) := by linarith [ha.positive]
  have ha' := apos
  rw [minZ,Nat.cast_max,← max_div_div_right ha'.le]
  apply max_le
  · refine (div_le_div_of_nonneg_right (down_le _ _) ha'.le).trans ?_
    push_cast
    field_simp
    linarith only [h₁]
  · refine (div_le_div_of_nonneg_right (down_le _ _) ha'.le).trans ?_
    push_cast
    field_simp
    linarith only [h₂]

lemma dist_code_le (ha : Path.Normalized a H β) (hB : β ≤ (B:ℝ)/1000)
    (hz : (z:ℝ)/A ≤ x) (hi : (i:ℝ)/1000 ≤ β*x) (hj : β*x ≤ (j:ℝ)/1000) :
    (distCode z B i j:ℝ)/A ≤ distSq a x := by
  have hp := ha.positive
  have ha' := apos
  have hx : 0 ≤ x := (by positivity : 0 ≤ (z:ℝ)/A).trans hz
  unfold distCode
  split
  next hl =>
    have h₁ : 3*(j:ℝ) ≤ 2000 := by exact_mod_cast hl
    have h₂ : 27*j*j ≤ 16*A := by
      unfold A
      have := Nat.mul_le_mul hl hl
      nlinarith
    refine (div_le_div_of_nonneg_right (down_le _ _) ha'.le).trans ?_
    refine le_trans ?_ (floor_dist_low ha hx)
    rw [Nat.cast_mul,Nat.cast_sub h₂]
    have h₃ : 0 ≤ 1-27*((j:ℝ)/1000)^2/16 := by nlinarith
    refine le_trans (le_of_eq ?_) (mul_le_mul (pow_le_pow_left₀ (by positivity) hz 2)
      (sub_le_sub le_rfl (by gcongr)) h₃ (sq_nonneg _))
    norm_num only [A,Nat.cast_mul,Nat.cast_ofNat]
    ring
  split
  next hh =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    have hl : 2000 ≤ 3*(i:ℝ) := by exact_mod_cast hh.1
    have hu : (j:ℝ) ≤ 1000 := by exact_mod_cast hh.2
    have h₀ : 0 < (B:ℝ) := by linarith
    refine (div_le_div_of_nonneg_right (down_le _ _) ha'.le).trans ?_
    refine le_trans ?_ (floor_dist_high ha (by linarith) (by linarith))
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hh.2]
    push_cast
    refine le_trans (b := (1-(j:ℝ)/1000)^2/((B:ℝ)/1000)^2) (le_of_eq ?_) ?_
    · field_simp
    · gcongr
      linarith
  · rw [Nat.cast_zero,zero_div]
    exact dot_self_nonneg _

lemma baseline (ha : Path.Normalized a H β) (hB : β ≤ (B:ℝ)/1000)
    (hz : (z:ℝ)/A ≤ x) (hi : (i:ℝ)/1000 ≤ β*x) (hj : β*x ≤ (j:ℝ)/1000) :
    min (dropCost (1.06^2)) (product a x) ≤
      (floorBell (max (distCode z B i j) 1123600):ℝ)/E := by
  refine le_trans ?_ (floor_bell _)
  have ha' := apos
  rw [Nat.cast_max,← max_div_div_right ha'.le]
  rcases le_total ((distCode z B i j:ℝ)/A) (((1123600:ℕ):ℝ)/A) with h|h
  · rw [max_eq_right h]
    exact (min_le_left _ _).trans (drop_anti (by norm_num [A]))
  · rw [max_eq_left h]
    exact (min_le_right _ _).trans ((le_abs_self _).trans ((gaussian a x).trans
      (drop_anti (dist_code_le ha hB hz hi hj))))

end
end Halfspace.Two.Sel.Middle
