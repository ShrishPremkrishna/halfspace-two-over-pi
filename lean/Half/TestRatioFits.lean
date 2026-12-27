import Half.TestRatioCost
import Half.TestRatioTables

/-! # A common ordinary shift and checked inverse parameters -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b l : ℝ}

lemma seven_stop (hd : 100 ≤ mass k) : 7 ≤ endpointX k := by
  have hs : 10 ≤ √(mass k) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  unfold endpointX
  nlinarith only [hs,pi_gt_three]

namespace LowData
variable (h : LowData k b l)
include h

lemma ratio_budget {J p : ℝ} (hj : 0 < J) (hp : 0.05 ≤ p)
    (hl : l ≤ J*(p^4*400-p^2)) : ∃ q, Budget k J (p*√(mass k)) q := by
  have hn := h.pos
  have hs : 20 ≤ √(mass k) := (le_sqrt (by norm_num) hn.le).mpr (by linarith only [h.large])
  apply tangent_budget (by nlinarith)
  rw [h.fourth,mul_pow,mul_pow,sq_sqrt hn.le,
    show √(mass k)^4 = mass k^2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hn.le]]
  have ht : p^4*400-p^2 ≤ p^4*mass k-p^2 := by
    linarith only [mul_le_mul_of_nonneg_left h.large (show 0 ≤ p^4 by positivity)]
  have he := hl.trans (mul_le_mul_of_nonneg_left ht hj.le)
  linarith only [mul_le_mul_of_nonneg_right he hn.le]

lemma base_budget : ∃ q, Budget k 2 (0.196*√(mass k)) q :=
  h.ratio_budget (by norm_num) (by norm_num) (by linarith only [h.ratio])

lemma base_fits : Fits k baseOrd := by
  have hn := h.pos
  obtain ⟨q,hq⟩ := h.base_budget
  have hh : PriceCap (unitBlock k) 2 (micro baseOrd.H) := hq.price hn
    (by norm_num) (by norm_num) (by norm_num [baseOrd,micro]; linarith)
  refine ⟨seven_stop (by linarith only [h.large]),retained_ones hn ?_,hh,
    hh.mono (by norm_num) le_rfl (by norm_num)⟩
  norm_num [baseOrd,micro]
  linarith only [h.frequent,hn]

lemma ratio_fits {s : ShiftSpec}
    (hw : (micro s.W)^2 ≤ 1-l/3)
    (hh : 0.05 ≤ micro s.H/2) (hv : 0.05 ≤ micro s.V/2)
    (h₂ : l ≤ 2*((micro s.H/2)^4*400-(micro s.H/2)^2))
    (h₄ : l ≤ 4*((micro s.V/2)^4*400-(micro s.V/2)^2)) :
    Fits k s := by
  have hn := h.pos
  obtain ⟨_,hq⟩ := h.ratio_budget (by norm_num) hh h₂
  obtain ⟨_,hu⟩ := h.ratio_budget (by norm_num) hv h₄
  refine ⟨seven_stop (by linarith only [h.large]),retained_ones hn ?_,
    hq.price hn (by norm_num) (by norm_num) (by linarith),
    hu.price hn (by norm_num) (by norm_num) (by linarith)⟩
  have he := count_ones k
  rw [h.fourth] at he
  linarith only [he,mul_le_mul_of_nonneg_right hw hn.le]

end LowData
end
end Halfspace.Two.Test
