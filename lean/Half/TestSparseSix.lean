import Half.TestSparseTest
import Half.TestSparseTables6

/-! # The 6-odd selection, including the low fourth ratios -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {k : Fin n → ℤ} {R : ℝ}

namespace SparseData
variable (h : SparseData k R 350 6) (hq : odds k = 6)
include h hq

private lemma priceSix44 (hr : R ≤ 4.4) :
    EndPrice k 1.1 0.04269 0.000122 0.00035 := by
  have hs : Nonempty (pick6_44.Selection k) := by
    apply h.budget (l := 1/6) (P := 1) (W := 4.4-4+3*6/350)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick6_44]
  have hr' : 1.04 ≤ micro 56000*√(mass k) := by
    have hx : 18.7 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick6_44])
    (by norm_num [micro,pick6_44]) (by decide) hr' (by decide) pick6_44_pair pick6_44_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceSix55 (hr : R ≤ 5.5) :
    EndPrice k 1.1 0.084335 0.001069 0.002519 := by
  have hs : Nonempty (pick6_55.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 5.5-4+3*6/350)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick6_55]
  have hr' : 1.04 ≤ micro 56000*√(mass k) := by
    have hx : 18.7 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick6_55])
    (by norm_num [micro,pick6_55]) (by decide) hr' (by decide) pick6_55_pair pick6_55_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceSix68 (hr : R ≤ 6.8) :
    EndPrice k 1.1 0.114662 0.00229 0.005076 := by
  have hs : Nonempty (pick6_68.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 6.8-4+3*6/350)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick6_68]
  have hr' : 1.04 ≤ micro 56000*√(mass k) := by
    have hx : 18.7 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick6_68])
    (by norm_num [micro,pick6_68]) (by decide) hr' (by decide) pick6_68_pair pick6_68_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceSix80 (hr : R ≤ 8) :
    EndPrice k 1.1 0.151843 0.004189 0.008877 := by
  have hs : Nonempty (pick6_80.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 8-4+3*6/350)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick6_80]
  have hr' : 1.04 ≤ micro 56000*√(mass k) := by
    have hx : 18.7 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick6_80])
    (by norm_num [micro,pick6_80]) (by decide) hr' (by decide) pick6_80_pair pick6_80_bands
  norm_num [micro] at he ⊢
  exact he

private lemma caseSix0 (hl : 3.94 ≤ R) (hr : R ≤ 4.4) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six h.cutoff hq.le
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceSix44 hq (by linarith only [hr])
  refine h.compare (s := 0.04208) (c := 0.978733) (W := 0.451429) (p := 0.046473)
    (e := 0.008065) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseSix1 (hl : 4.4 ≤ R) (hr : R ≤ 4.8) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six h.cutoff hq.le
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceSix55 hq (by linarith only [hr])
  refine h.compare (s := 0.055367) (c := 0.971922) (W := 0.851429) (p := 0.072711)
    (e := 0.013165) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseSix2 (hl : 4.8 ≤ R) (hr : R ≤ 5.5) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six h.cutoff hq.le
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceSix55 hq (by linarith only [hr])
  refine h.compare (s := 0.072538) (c := 0.963048) (W := 1.551429) (p := 0.112041)
    (e := 0.022124) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseSix3 (hl : 5.5 ≤ R) (hr : R ≤ 6.25) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six h.cutoff hq.le
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceSix68 hq (by linarith only [hr])
  refine h.compare (s := 0.087005) (c := 0.955507) (W := 2.301429) (p := 0.149324)
    (e := 0.032222) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseSix4 (hl : 6.25 ≤ R) (hr : R ≤ 7) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six h.cutoff hq.le
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceSix80 hq (by linarith only [hr])
  refine h.compare (s := 0.099262) (c := 0.949072) (W := 3.051429) (p := 0.183586)
    (e := 0.042983) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseSix5 (hl : 7 ≤ R) (hr : R ≤ 8) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six h.cutoff hq.le
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceSix80 hq (by linarith only [hr])
  refine h.compare (s := 0.113456) (c := 0.941564) (W := 4.051429) (p := 0.226103)
    (e := 0.058425) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

lemma stableSix : Stable k 0.70 := by
  have low : 3.94 ≤ R := h.lower (by norm_num) (by norm_num)
  rcases le_total R 4.4 with ht|ht0
  · exact h.caseSix0 hq low ht
  rcases le_total R 4.8 with ht|ht1
  · exact h.caseSix1 hq ht0 ht
  rcases le_total R 5.5 with ht|ht2
  · exact h.caseSix2 hq ht1 ht
  rcases le_total R 6.25 with ht|ht3
  · exact h.caseSix3 hq ht2 ht
  rcases le_total R 7 with ht|ht4
  · exact h.caseSix4 hq ht3 ht
  exact h.caseSix5 hq ht4 h.hi

end SparseData

theorem uniform_six (he : EvenForm k) (hd : 350 ≤ mass k)
    (hq : odds k = 6) (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) :
    Stable k 0.70 := by
  have hp : 0 < mass k := by linarith
  have hlo : 1 ≤ ratio k := by
    have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => int_sq_gap (k i)
    apply (le_div_iff₀ hp).mpr
    rw [one_mul,mass,dot_self_eq]
    exact hl
  have h : SparseData k (ratio k) 350 6 :=
    ⟨⟨by linarith,he,(div_mul_cancel₀ _ hp.ne').symm,hlo,(div_le_iff₀ hp).mpr hr⟩,
      hd,by norm_num,by exact_mod_cast hq.le⟩
  exact h.stableSix hq

end Halfspace.Two.Test
