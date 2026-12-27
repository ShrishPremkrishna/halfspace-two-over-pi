import Half.TestEndError
import Half.TestLowBounds
import Half.TestMiddle

/-! # The largest-coordinate cutoff for intermediate fourth ratios -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b R d a y : ℝ}

structure MidData (k : Fin n → ℤ) (b R : ℝ) extends EndBounds k where
  three : 3 ≤ b
  bound : ∀ i, |vec k i| ≤ b
  attains : ∃ i, |vec k i| = b
  scale : 16*b^2 ≤ mass k
  fourth : (∑ i, vec k i ^ 4) = R*mass k
  lo : 2.1 ≤ R
  hi : R ≤ 4.2

def cutAngle (b : ℝ) := 1.57/b
def cutRate (d : ℝ) := 0.774*√d

lemma bell486 : bell 4.86 ≤ 0.0000075 := by
  have he := upperExp_valid (by decide : (0:ℤ) ≤ 23619600000000)
  have hu : upperExp 23619600000000 ≤ 7500000 := by decide +kernel
  rw [show pico 23619600000000 = (4.86:ℝ)^2 by norm_num [pico]] at he
  refine he.trans ?_
  unfold pico
  linarith only [show (upperExp 23619600000000:ℝ) ≤ 7500000 by exact_mod_cast hu]

lemma tail486 (hy : 4.86 ≤ y) : y*bell y ≤ 0.000037 ∧ bell y/y ≤ 0.0000016 := by
  refine ⟨(bell_weight_anti (by norm_num : (1:ℝ) ≤ 4.86) hy).trans ?_,?_⟩
  · linarith only [bell486]
  rw [div_le_iff₀ (by linarith)]
  linarith only [hy,(bell_anti (by norm_num) hy).trans bell486]

lemma mid_factor (hd : 162 ≤ d) (ha : 5.3 ≤ √d*a) (hl : R ≤ 4.2) :
    12*0.0814*area ≤ secondFactor d a - 15*((R-1)*d)/(24*d^2)*area := by
  have hp : 0 < d := by linarith
  have h₁ : 0.251/d ≤ 0.00155 := by rw [div_le_iff₀ hp]; linarith
  have h₂ : 1/d ≤ 0.00618 := by rw [div_le_iff₀ hp]; linarith
  have h₃ : 15*((R-1)*d)/(24*d^2) ≤ 0.01235 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hl hp.le,mul_le_mul_of_nonneg_left hd hp.le,hp]
  have h₄ := mul_le_mul (show 0.99845 ≤ 1-0.251/d by linarith)
    (show 0.99382 ≤ 1-1/d by linarith) (by norm_num) (by linarith)
  unfold secondFactor
  rw [add_mul,one_div (√d*a),← div_eq_inv_mul]
  linarith only [short_tail ha,low_bell_tail ha,one_area,
    mul_le_mul_of_nonneg_right h₃ area_pos.le,mul_le_mul_of_nonneg_right h₄ area_pos.le]

namespace MidData
variable (h : MidData k b R)
include h

lemma pos : 0 < mass k := by linarith only [h.large]

lemma angle : 0 < cutAngle b ∧ cutAngle b ≤ 0.53 ∧ cutAngle b ≤ π/4 := by
  have hb : 0 < b := by linarith only [h.three]
  have hu : cutAngle b ≤ 0.53 := (div_le_iff₀ hb).mpr (by linarith only [h.three])
  exact ⟨by unfold cutAngle; positivity,hu,by linarith [pi_gt_three]⟩

lemma unit_cut (i : Fin n) : cutAngle b*|vec k i| ≤ 1.57 := by
  have hb : 0 < b := by linarith only [h.three]
  exact (mul_le_mul_of_nonneg_left (h.bound i) h.angle.1.le).trans_eq (div_mul_cancel₀ _ hb.ne')

lemma cutoff :
    4.86 ≤ cutAngle b*cutRate (mass k) ∧
    √(mass k) ≤ 1.25*(cutAngle b*cutRate (mass k))^2 := by
  have hb : 0 < b := by linarith only [h.three]
  have hp := h.pos
  obtain ⟨i,hi⟩ := h.attains
  have hs := single_le_sum (f := fun j => vec k j ^ 4 - vec k j ^ 2)
    (fun j _ => sub_nonneg.mpr (int_sq_gap (k j))) (mem_univ i)
  rw [sum_sub_distrib,h.fourth,← dot_self_eq,← show mass k = dot (vec k) (vec k) from rfl,
    ← Even.pow_abs (by decide : Even (4:ℕ)),← sq_abs,hi] at hs
  have hm : b^2 ≤ 1.84*√(mass k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hp.le]
    linarith only [hs,h.scale,mul_le_mul_of_nonneg_right h.hi hp.le,hp]
  unfold cutAngle cutRate
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,div_pow,mul_pow,sq_sqrt hp.le]
    field_simp
    linarith only [h.scale,hp]
  rw [mul_pow,div_pow,mul_pow,sq_sqrt hp.le]
  field_simp
  have hh := mul_le_mul_of_nonneg_right hm (sqrt_nonneg (mass k))
  rw [mul_assoc,mul_self_sqrt hp.le] at hh
  linarith only [hh,hp]

lemma inner_cut : 5.3 ≤ √(mass k)*cutAngle b := by
  have he := h.cutoff.1
  unfold cutRate at he
  linarith only [he]

lemma first_distance (t : ℝ) (ht : t ∈ Set.Icc (cutAngle b) (π/4)) :
    (t*cutRate (mass k))^2 ≤ distanceSq (t • vec k) := by
  refine le_trans ?_ (quarter_first (h.angle.1.le.trans ht.1) ht.2 h.ratio)
  rw [cutRate,mul_pow,mul_pow,sq_sqrt h.pos.le]
  linarith only [mul_nonneg h.pos.le (sq_nonneg t)]

end MidData
end
end Halfspace.Two.Test
