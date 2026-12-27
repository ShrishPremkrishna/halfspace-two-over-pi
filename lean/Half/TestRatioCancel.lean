import Half.TestRatioFits
import Half.TestMassInt

/-! # One ordinary table covers all cancellations in the large low-ratio range -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {b l : ℝ}

private def ratioMass : MassPlan := ⟨3840000,2918400,34000,977000,1038000⟩

private lemma ratio_tail : tailGuard ratioMass baseMerge.W = true := by decide +kernel

namespace LowData
variable (h : LowData k b l)
include h

lemma ratio_range (s : PairData v) :
    0.923*mass k ≤ mass (s.merge k) ∧ mass (s.merge k) ≤ 1.077*mass k := by
  obtain ⟨_,hq⟩ := h.base_budget
  have he := s.merge_mass hq
  rw [mul_pow,sq_sqrt h.pos.le] at he
  constructor <;> linarith only [he.1,he.2]

lemma ratio_merge_fits (s : PairData v) : Fits (s.merge k) baseMerge := by
  obtain ⟨_,hq⟩ := h.base_budget
  have hd := h.large
  obtain ⟨hl,hu⟩ := h.ratio_range s
  have hp : 0 < mass (s.merge k) := by linarith
  have hh : PriceCap (unitBlock (s.merge k)) 2 (micro baseMerge.H) := by
    apply s.merge_price hq hp
    norm_num [baseMerge,micro]
    apply le_of_sq_le_sq _ (by positivity)
    simp only [div_pow,mul_pow,sq_sqrt hp.le,sq_sqrt h.pos.le]
    linarith only [hd,hl]
  refine ⟨seven_stop (by linarith),retained_ones hp ?_,hh,hh.mono (by norm_num) le_rfl (by norm_num)⟩
  norm_num [baseMerge,micro]
  linarith only [s.merge_ones k,h.frequent,hu,hd]

lemma ratio_merge_mass (s : PairData v) :
    MassTest (s.merge k) (micro baseMerge.W) (micro ratioMass.p) := by
  obtain ⟨_,hq⟩ := h.base_budget
  have hd := h.large
  obtain ⟨hl,hu⟩ := h.ratio_range s
  have hp : 0 < mass (s.merge k) := by linarith
  obtain ⟨hx,hx',hK,_,he⟩ := tail_valid ratio_tail
  refine ⟨micro ratioMass.x,micro ratioMass.K,hx,hx'.trans (h.ratio_merge_fits s).stop,hK,?_,?_,he⟩
  · rw [unit_fourth hp,div_le_iff₀ (by positivity)]
    refine (s.merge_fourth hq).trans ?_
    rw [h.fourth,mul_pow,mul_pow,show √(mass k)^4 = mass k^2 by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt h.pos.le]]
    norm_num [ratioMass,micro]
    have hh := pow_le_pow_left₀ (by have := h.pos; positivity) hl 2
    linarith only [hh,mul_le_mul_of_nonneg_right hd h.pos.le,
      mul_le_mul_of_nonneg_right h.ratio h.pos.le,h.pos]
  intro i
  rw [unit_abs,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (s.merge_size hq i) hx.le).trans ?_
  norm_num [ratioMass,micro]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,div_pow,sq_sqrt hp.le,sq_sqrt h.pos.le]
  linarith only [hl,hd]

lemma ratio_cancel (s : PairData v) :
    CancelTest k (s.merge k) 0.279 := by
  have hd := h.large
  obtain ⟨hl,hu⟩ := h.ratio_range s
  refine cancel_of_entry (r := 1.038) baseMerge_entry (s.even h.even)
    (by linarith) (h.ratio_merge_fits s) (h.ratio_merge_mass s)
    (by norm_num [micro,ratioMass]) (by norm_num [micro,baseMerge]) rfl (by norm_num)
    (by linarith) (by norm_num [micro,ratioMass,baseMerge])

end LowData
end
end Halfspace.Two.Test
