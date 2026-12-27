import Half.TestMidShift
import Half.TestExcess

/-! # A common fourth-root cutoff through ratio eight -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R d a c y : ℝ}

structure HighData (k : Fin n → ℤ) (R : ℝ) : Prop where
  large : 308 ≤ mass k
  even : EvenForm k
  fourth : (∑ i, vec k i ^ 4) = R*mass k
  lo : 1 ≤ R
  hi : R ≤ 8

def highA (d : ℝ) := 0.959 / √(√d)
def highB (d : ℝ) := 1.082 / √(√d)
def highRate (d : ℝ) := 0.88 * √d

lemma high_area : 1.25 ≤ area := by
  unfold area
  exact (le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_d4])

lemma high_tail (hy : 3.98 ≤ y) :
    y*bell y ≤ 0.00146 ∧ bell y/y ≤ 0.000093 := by
  have he : bell 3.98 ≤ 0.000365 := by
    have hu : upperExp ((3980000:ℤ)^2) ≤ 365000000 := by decide +kernel
    have hh := (bell_grid 3980000).trans
      (show pico (upperExp ((3980000:ℤ)^2)) ≤ pico 365000000 from
        div_le_div_of_nonneg_right (by exact_mod_cast hu) (by norm_num))
    norm_num [micro,pico] at hh ⊢
    exact hh
  constructor
  · exact (bell_weight_anti (by norm_num) hy).trans (by linarith)
  rw [div_le_iff₀ (by linarith)]
  linarith only [hy,he,bell_anti (by norm_num) hy]

lemma high_factor (hd : 308 ≤ d) (ha : 3.98 ≤ √d*a) (hl : R ≤ 8) :
    12*0.0816*area ≤ secondFactor d a - 15*((R-1)*d)/(24*d^2)*area := by
  have hp : 0 < d := by linarith
  have h₁ : 0.251/d ≤ 0.00082 := by rw [div_le_iff₀ hp]; linarith
  have h₂ : 1/d ≤ 0.00325 := by rw [div_le_iff₀ hp]; linarith
  have h₃ : 15*((R-1)*d)/(24*d^2) ≤ 0.01421 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hl hp.le,mul_le_mul_of_nonneg_left hd hp.le,hp]
  have h₄ := mul_le_mul (show 0.99918 ≤ 1-0.251/d by linarith)
    (show 0.99675 ≤ 1-1/d by linarith) (by norm_num) (by linarith)
  unfold secondFactor
  rw [add_mul,one_div (√d*a),← div_eq_inv_mul]
  linarith only [(high_tail ha).1,(high_tail ha).2,high_area,
    mul_le_mul_of_nonneg_right h₃ area_pos.le,mul_le_mul_of_nonneg_right h₄ area_pos.le]

lemma high_sin_cost (ha : 0 < a) (hu : a ≤ 0.4) (hc : 0 < c)
    (hy : 3.98 ≤ a*c) (hx : 0.919 ≤ a^2*c) (hr : √d ≤ 1.137*c) :
    √d*(bell (a*c)/(a*c*c)/sin a^2) ≤ 0.0017*area := by
  have hs : 0.973*a ≤ sin a := by
    linarith only [sin_ge_sub_cube ha.le,ha,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu 2) ha.le]
  have hn : 0 < sin a := by linarith
  have h₁ : 0.89 ≤ (a*c)*sin a := by
    linarith only [hx,mul_le_mul_of_nonneg_left hs (show 0 ≤ a*c by positivity)]
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_left h₂ (bell_pos (a*c)).le
  have h₄ := mul_le_mul_of_nonneg_right (high_tail hy).1 (show 0 ≤ a*c*sin a^2 by positivity)
  refine (mul_le_mul_of_nonneg_right hr (by have := bell_pos (a*c); positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left high_area (by norm_num))
  field_simp
  rw [mul_comm c a]
  linarith only [h₃,h₄,mul_nonneg (mul_nonneg ha.le hc.le) (sq_nonneg (sin a))]

namespace HighData
variable (h : HighData k R)
include h

lemma pos : 0 < mass k := by linarith only [h.large]

lemma root : 17.54 ≤ √(mass k) :=
  (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.large])

lemma fourthRoot : 4.187 ≤ √(√(mass k)) :=
  (le_sqrt (by norm_num) (sqrt_nonneg _)).mpr (by linarith only [h.root])

lemma cap {s : ℝ} (hs : 1 ≤ s) (hr : R-1 ≤ s^2-s*50/877) (i : Fin n) :
    vec k i ^ 2 ≤ s*√(mass k) := by
  have he := single_le_sum (f := fun j => vec k j ^ 4-vec k j ^ 2)
    (fun j _ => sub_nonneg.mpr (int_sq_gap (k j))) (mem_univ i)
  rw [sum_sub_distrib,h.fourth,← dot_self_eq,← show mass k = dot (vec k) (vec k) from rfl] at he
  have hp : 1 ≤ s*√(mass k) := one_le_mul_of_one_le_of_one_le hs (by linarith only [h.root])
  have hh : s*√(mass k) ≤ s*50/877*mass k := by
    have ht := mul_le_mul_of_nonneg_right h.root (sqrt_nonneg (mass k))
    rw [← sq,sq_sqrt h.pos.le] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ s)]
  by_contra! hn
  have ht := mul_pos (sub_pos.mpr hn) (by linarith only [hp,hn] :
    0 < vec k i ^ 2 + s*√(mass k)-1)
  have hq : (s*√(mass k))^2 = s^2*mass k := by rw [mul_pow,sq_sqrt h.pos.le]
  linarith only [ht,he,hq,hh,mul_le_mul_of_nonneg_right hr h.pos.le]

lemma angles :
    0 < highA (mass k) ∧ highA (mass k) ≤ highB (mass k) ∧ highB (mass k) ≤ 0.4 := by
  have hp := h.pos
  unfold highA highB
  refine ⟨by positivity,by gcongr; norm_num,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [h.fourthRoot]

lemma limits (i : Fin n) :
    highA (mass k)*|vec k i| ≤ 1.57 ∧ highB (mass k)*|vec k i| ≤ 1.77 := by
  have hp := h.pos
  have hx := h.cap (s := 2.675) (by norm_num) (by linarith only [h.hi]) i
  unfold highA highB
  constructor <;> rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] <;>
    apply le_of_sq_le_sq _ (by positivity) <;>
    rw [mul_pow,mul_pow,sq_abs,sq_sqrt (sqrt_nonneg _)] <;>
    linarith only [hx,sqrt_nonneg (mass k)]

lemma cuts :
    3.98 ≤ √(mass k)*highA (mass k) ∧
    3.98 ≤ highB (mass k)*highRate (mass k) ∧
    highA (mass k)^2*√(mass k) = 0.959^2 ∧
    highB (mass k)^2*highRate (mass k) = 1.082^2*0.88 := by
  have hp := h.pos
  have hx := sq_sqrt (sqrt_nonneg (mass k))
  unfold highA highB highRate
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hx,sqrt_nonneg (√(mass k)),mul_le_mul_of_nonneg_right h.fourthRoot (sqrt_nonneg (√(mass k)))]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hx,sqrt_nonneg (√(mass k)),mul_le_mul_of_nonneg_right h.fourthRoot (sqrt_nonneg (√(mass k)))]
  · rw [div_pow,hx,div_mul_cancel₀ _ (by positivity)]
  rw [div_pow,hx,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity)]

end HighData
end
end Halfspace.Two.Test
