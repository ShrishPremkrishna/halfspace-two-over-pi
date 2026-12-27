import Half.TestSparseTest
import Half.TestSparseTables8

/-! # The 8-odd selection, including the low fourth ratios -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {k : Fin n → ℤ} {R : ℝ}

namespace SparseData
variable (h : SparseData k R 308 22) (hq : 8 ≤ odds k)
include h hq

private lemma priceEight55 (hr : R ≤ 5.5) :
    EndPrice k 1.1 0.034549 0.000441 0.001205 := by
  have hs : Nonempty (pick8_55.Selection k) := by
    apply h.budget (l := 1/21) (P := 47/7) (W := 5.5-4+3*22/308)
      hq hr rfl (by constructor <;> norm_num) (.inr (by norm_num))
    all_goals norm_num [micro,pick8_55]
  have hr' : 1.04 ≤ micro 60000*√(mass k) := by
    have hx : 17.54 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick8_55])
    (by norm_num [micro,pick8_55]) (by decide) hr' (by decide) pick8_55_pair pick8_55_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceEight68 (hr : R ≤ 6.8) :
    EndPrice k 1.1 0.061727 0.001296 0.003344 := by
  have hs : Nonempty (pick8_68.Selection k) := by
    apply h.budget (l := 1/21) (P := 47/7) (W := 6.8-4+3*22/308)
      hq hr rfl (by constructor <;> norm_num) (.inr (by norm_num))
    all_goals norm_num [micro,pick8_68]
  have hr' : 1.04 ≤ micro 60000*√(mass k) := by
    have hx : 17.54 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick8_68])
    (by norm_num [micro,pick8_68]) (by decide) hr' (by decide) pick8_68_pair pick8_68_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceEight80 (hr : R ≤ 8) :
    EndPrice k 1.1 0.102683 0.003087 0.007621 := by
  have hs : Nonempty (pick8_80.Selection k) := by
    apply h.budget (l := 1/21) (P := 47/7) (W := 8-4+3*22/308)
      hq hr rfl (by constructor <;> norm_num) (.inr (by norm_num))
    all_goals norm_num [micro,pick8_80]
  have hr' : 1.04 ≤ micro 60000*√(mass k) := by
    have hx : 17.54 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick8_80])
    (by norm_num [micro,pick8_80]) (by decide) hr' (by decide) pick8_80_pair pick8_80_bands
  norm_num [micro] at he ⊢
  exact he

private lemma caseEight0 (hl : 3.78 ≤ R) (hr : R ≤ 4.6) :
    Stable k 0.70 := by
  have hh : Physical k 0.0118 := physical55 h.large (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceEight55 hq (by linarith only [hr])
  refine h.compare (s := 0.05832) (c := 0.970401) (W := 0.814286) (p := 0.07422)
    (e := 0.014042) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseEight1 (hl : 4.6 ≤ R) (hr : R ≤ 5.5) :
    Stable k 0.70 := by
  have hh : Physical k 0.0118 := physical55 h.large (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceEight55 hq (by linarith only [hr])
  refine h.compare (s := 0.081381) (c := 0.958446) (W := 1.714286) (p := 0.125432)
    (e := 0.026927) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseEight2 (hl : 5.5 ≤ R) (hr : R ≤ 6.8) :
    Stable k 0.70 := by
  have hh : Physical k 0.0173 := physical68 h.large (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceEight68 hq (by linarith only [hr])
  refine h.compare (s := 0.105634) (c := 0.945709) (W := 3.014286) (p := 0.188709)
    (e := 0.047341) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseEight3 (hl : 6.8 ≤ R) (hr : R ≤ 7.5) :
    Stable k 0.70 := by
  have hh : Physical k 0.0343 := physical75 h.large (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceEight80 hq (by linarith only [hr])
  refine h.compare (s := 0.116501) (c := 0.939946) (W := 3.714286) (p := 0.2198)
    (e := 0.059371) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseEight4 (hl : 7.5 ≤ R) (hr : R ≤ 7.9) :
    Stable k 0.70 := by
  have hh : Physical k 0.0796 := physical79 h.large (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceEight80 hq (by linarith only [hr])
  refine h.compare (s := 0.122253) (c := 0.936881) (W := 4.114286) (p := 0.236895)
    (e := 0.06658) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseEight5 (hl : 7.9 ≤ R) (hr : R ≤ 8) :
    Stable k 0.70 := by
  have hh : Physical k 0.1031 := physical80 h.large (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceEight80 hq (by linarith only [hr])
  refine h.compare (s := 0.123647) (c := 0.936137) (W := 4.214286) (p := 0.241102)
    (e := 0.068421) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

lemma stableEight : Stable k 0.70 := by
  have low : 3.78 ≤ R := h.lower (by norm_num) (by norm_num)
  rcases le_total R 4.6 with ht|ht0
  · exact h.caseEight0 hq low ht
  rcases le_total R 5.5 with ht|ht1
  · exact h.caseEight1 hq ht0 ht
  rcases le_total R 6.8 with ht|ht2
  · exact h.caseEight2 hq ht1 ht
  rcases le_total R 7.5 with ht|ht3
  · exact h.caseEight3 hq ht2 ht
  rcases le_total R 7.9 with ht|ht4
  · exact h.caseEight4 hq ht3 ht
  exact h.caseEight5 hq ht4 h.hi

end SparseData

theorem uniform_eight_to_twenty_two (he : EvenForm k) (hd : 308 ≤ mass k)
    (hq : 8 ≤ odds k) (hu : odds k ≤ 22) (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) :
    Stable k 0.70 := by
  have hp : 0 < mass k := by linarith
  have hlo : 1 ≤ ratio k := by
    have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => int_sq_gap (k i)
    apply (le_div_iff₀ hp).mpr
    rw [one_mul,mass,dot_self_eq]
    exact hl
  have h : SparseData k (ratio k) 308 22 :=
    ⟨⟨by linarith,he,(div_mul_cancel₀ _ hp.ne').symm,hlo,(div_le_iff₀ hp).mpr hr⟩,
      hd,by norm_num,by exact_mod_cast hu⟩
  exact h.stableEight hq

end Halfspace.Two.Test
