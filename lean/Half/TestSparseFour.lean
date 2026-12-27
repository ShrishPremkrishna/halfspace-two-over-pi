import Half.TestSparseFourTest
import Half.TestSparseBands4

/-! # The fourth-ratio bins for exactly four odd entries -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {k : Fin n → ℤ} {R : ℝ}

namespace SparseData
variable (h : SparseData k R 600 4) (hq : odds k = 4)
include h hq

private lemma priceFour415 (hr : R ≤ 4.15) :
    EndPrice k 1 0.1155 0.000369 0.000911 := by
  have hs : Nonempty (pick4_415.Selection k) := by
    apply h.budget (l := 1/6) (P := 1) (W := 4.15-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_415]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_415])
    (by norm_num [micro,pick4_415]) (by decide) hr' (by decide) pick4_415_pair pick4_415_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour430 (hr : R ≤ 4.3) :
    EndPrice k 1 0.1375 0.001127 0.002269 := by
  have hs : Nonempty (pick4_430.Selection k) := by
    apply h.budget (l := 1/6) (P := 1) (W := 4.3-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_430]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_430])
    (by norm_num [micro,pick4_430]) (by decide) hr' (by decide) pick4_430_pair pick4_430_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour450 (hr : R ≤ 4.5) :
    EndPrice k 1 0.1435 0.001407 0.002725 := by
  have hs : Nonempty (pick4_450.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 4.5-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_450]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_450])
    (by norm_num [micro,pick4_450]) (by decide) hr' (by decide) pick4_450_pair pick4_450_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour480 (hr : R ≤ 4.8) :
    EndPrice k 1 0.1525 0.001892 0.003485 := by
  have hs : Nonempty (pick4_480.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 4.8-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_480]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_480])
    (by norm_num [micro,pick4_480]) (by decide) hr' (by decide) pick4_480_pair pick4_480_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour520 (hr : R ≤ 5.2) :
    EndPrice k 1 0.1645 0.002667 0.004645 := by
  have hs : Nonempty (pick4_520.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 5.2-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_520]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_520])
    (by norm_num [micro,pick4_520]) (by decide) hr' (by decide) pick4_520_pair pick4_520_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour550 (hr : R ≤ 5.5) :
    EndPrice k 1 0.1735 0.003351 0.005628 := by
  have hs : Nonempty (pick4_550.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 5.5-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_550]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_550])
    (by norm_num [micro,pick4_550]) (by decide) hr' (by decide) pick4_550_pair pick4_550_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour580 (hr : R ≤ 5.8) :
    EndPrice k 1 0.1835 0.004126 0.006711 := by
  have hs : Nonempty (pick4_580.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 5.8-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_580]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_580])
    (by norm_num [micro,pick4_580]) (by decide) hr' (by decide) pick4_580_pair pick4_580_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour630 (hr : R ≤ 6.3) :
    EndPrice k 1 0.2005 0.005636 0.008751 := by
  have hs : Nonempty (pick4_630.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 6.3-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_630]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_630])
    (by norm_num [micro,pick4_630]) (by decide) hr' (by decide) pick4_630_pair pick4_630_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour700 (hr : R ≤ 7) :
    EndPrice k 1 0.2265 0.008246 0.012134 := by
  have hs : Nonempty (pick4_700.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 7-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_700]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_700])
    (by norm_num [micro,pick4_700]) (by decide) hr' (by decide) pick4_700_pair pick4_700_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour725 (hr : R ≤ 7.25) :
    EndPrice k 1 0.2355 0.009331 0.013502 := by
  have hs : Nonempty (pick4_725.Selection k) := by
    apply h.budget (l := 1/30) (P := 7.4) (W := 7.25-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_725]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_725])
    (by norm_num [micro,pick4_725]) (by decide) hr' (by decide) pick4_725_pair pick4_725_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour750 (hr : R ≤ 7.5) :
    EndPrice k 1 0.2455 0.010501 0.014959 := by
  have hs : Nonempty (pick4_750.Selection k) := by
    apply h.budget (l := 1/60) (P := 16.2) (W := 7.5-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_750]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_750])
    (by norm_num [micro,pick4_750]) (by decide) hr' (by decide) pick4_750_pair pick4_750_bands
  norm_num [micro] at he ⊢
  exact he

private lemma priceFour800 (hr : R ≤ 8) :
    EndPrice k 1 0.2565 0.011761 0.016509 := by
  have hs : Nonempty (pick4_800.Selection k) := by
    apply h.budget (l := 1/60) (P := 16.2) (W := 8-4+3*4/600)
      hq.ge hr rfl (by constructor <;> norm_num) (.inl hq.symm)
    all_goals norm_num [micro,pick4_800]
  have hr' : 1.04 ≤ micro 43000*√(mass k) := by
    have hx : 24.49 ≤ √(mass k) :=
      (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.cutoff])
    unfold micro
    push_cast
    linarith only [hx]
  have he := end_price h.large h.even hs (by norm_num [micro,pick4_800])
    (by norm_num [micro,pick4_800]) (by decide) hr' (by decide) pick4_800_pair pick4_800_bands
  norm_num [micro] at he ⊢
  exact he

private lemma caseFour0 (hl : 3.98 ≤ R) (hr : R ≤ 4.15) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour415 hq (by linarith only [hr])
  refine h.compare_four (s := 0.020493) (c := 0.9897) (W := 0.170001) (p := 0.019956)
    (e := 0.002518) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour1 (hl : 4.15 ≤ R) (hr : R ≤ 4.23) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour430 hq (by linarith only [hr])
  refine h.compare_four (s := 0.024017) (c := 0.987918) (W := 0.250001) (p := 0.026044)
    (e := 0.003254) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour2 (hl : 4.23 ≤ R) (hr : R ≤ 4.3) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour430 hq (by linarith only [hr])
  refine h.compare_four (s := 0.026667) (c := 0.986576) (W := 0.32) (p := 0.030973)
    (e := 0.003865) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour3 (hl : 4.3 ≤ R) (hr : R ≤ 4.36) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour450 hq (by linarith only [hr])
  refine h.compare_four (s := 0.02872) (c := 0.985535) (W := 0.380001) (p := 0.034982)
    (e := 0.004373) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour4 (hl : 4.36 ≤ R) (hr : R ≤ 4.46) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour450 hq (by linarith only [hr])
  refine h.compare_four (s := 0.031814) (c := 0.983964) (W := 0.48) (p := 0.041327)
    (e := 0.005198) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour5 (hl : 4.46 ≤ R) (hr : R ≤ 4.5) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour450 hq (by linarith only [hr])
  refine h.compare_four (s := 0.032961) (c := 0.983381) (W := 0.52) (p := 0.043767)
    (e := 0.005522) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour6 (hl : 4.5 ≤ R) (hr : R ≤ 4.54) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour480 hq (by linarith only [hr])
  refine h.compare_four (s := 0.034066) (c := 0.982819) (W := 0.56) (p := 0.046161)
    (e := 0.005844) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour7 (hl : 4.54 ≤ R) (hr : R ≤ 4.61) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour480 hq (by linarith only [hr])
  refine h.compare_four (s := 0.035909) (c := 0.981881) (W := 0.630001) (p := 0.050247)
    (e := 0.006404) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour8 (hl : 4.61 ≤ R) (hr : R ≤ 4.73) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour480 hq (by linarith only [hr])
  refine h.compare_four (s := 0.038846) (c := 0.980384) (W := 0.750001) (p := 0.056994)
    (e := 0.007355) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour9 (hl : 4.73 ≤ R) (hr : R ≤ 4.8) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour480 hq (by linarith only [hr])
  refine h.compare_four (s := 0.040452) (c := 0.979565) (W := 0.82) (p := 0.060801)
    (e := 0.007906) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour10 (hl : 4.8 ≤ R) (hr : R ≤ 4.85) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour520 hq (by linarith only [hr])
  refine h.compare_four (s := 0.041558) (c := 0.979) (W := 0.87) (p := 0.06347)
    (e := 0.008299) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour11 (hl : 4.85 ≤ R) (hr : R ≤ 4.95) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour520 hq (by linarith only [hr])
  refine h.compare_four (s := 0.04368) (c := 0.977916) (W := 0.970001) (p := 0.068694)
    (e := 0.009085) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour12 (hl : 4.95 ≤ R) (hr : R ≤ 5.15) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour520 hq (by linarith only [hr])
  refine h.compare_four (s := 0.047618) (c := 0.9759) (W := 1.170001) (p := 0.07875)
    (e := 0.010656) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour13 (hl : 5.15 ≤ R) (hr : R ≤ 5.36) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour550 hq (by linarith only [hr])
  refine h.compare_four (s := 0.051408) (c := 0.973956) (W := 1.380001) (p := 0.088847)
    (e := 0.012317) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour14 (hl : 5.36 ≤ R) (hr : R ≤ 5.5) :
    Stable k 0.70 := by
  have hh : Physical k 0.0036 := physical_four_low h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour550 hq (by linarith only [hr])
  refine h.compare_four (s := 0.053776) (c := 0.97274) (W := 1.52) (p := 0.095359)
    (e := 0.013432) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour15 (hl : 5.5 ≤ R) (hr : R ≤ 5.67) :
    Stable k 0.70 := by
  have hh : Physical k 0.0101 := physical_four_mid h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour580 hq (by linarith only [hr])
  refine h.compare_four (s := 0.056511) (c := 0.971333) (W := 1.69) (p := 0.103067)
    (e := 0.014799) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour16 (hl : 5.67 ≤ R) (hr : R ≤ 5.8) :
    Stable k 0.70 := by
  have hh : Physical k 0.0101 := physical_four_mid h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour580 hq (by linarith only [hr])
  refine h.compare_four (s := 0.05851) (c := 0.970304) (W := 1.82) (p := 0.108827)
    (e := 0.015852) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour17 (hl : 5.8 ≤ R) (hr : R ≤ 5.92) :
    Stable k 0.70 := by
  have hh : Physical k 0.0101 := physical_four_mid h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour630 hq (by linarith only [hr])
  refine h.compare_four (s := 0.060294) (c := 0.969384) (W := 1.94) (p := 0.114052)
    (e := 0.016833) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour18 (hl : 5.92 ≤ R) (hr : R ≤ 6.19) :
    Stable k 0.70 := by
  have hh : Physical k 0.0101 := physical_four_mid h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour630 hq (by linarith only [hr])
  refine h.compare_four (s := 0.064116) (c := 0.96741) (W := 2.210001) (p := 0.12552)
    (e := 0.019068) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour19 (hl : 6.19 ≤ R) (hr : R ≤ 6.3) :
    Stable k 0.70 := by
  have hh : Physical k 0.0101 := physical_four_mid h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour630 hq (by linarith only [hr])
  refine h.compare_four (s := 0.065606) (c := 0.96664) (W := 2.32) (p := 0.130088)
    (e := 0.019991) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour20 (hl : 6.3 ≤ R) (hr : R ≤ 6.4) :
    Stable k 0.70 := by
  have hh : Physical k 0.0101 := physical_four_mid h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour700 hq (by linarith only [hr])
  refine h.compare_four (s := 0.06693) (c := 0.965955) (W := 2.420001) (p := 0.134194)
    (e := 0.020836) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour21 (hl : 6.4 ≤ R) (hr : R ≤ 6.63) :
    Stable k 0.70 := by
  have hh : Physical k 0.0101 := physical_four_mid h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour700 hq (by linarith only [hr])
  refine h.compare_four (s := 0.069875) (c := 0.964429) (W := 2.65) (p := 0.143477)
    (e := 0.022801) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour22 (hl : 6.63 ≤ R) (hr : R ≤ 7) :
    Stable k 0.70 := by
  have hh : Physical k 0.0101 := physical_four_mid h.cutoff hq.le (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  have he := h.priceFour700 hq (by linarith only [hr])
  refine h.compare_four (s := 0.074358) (c := 0.962102) (W := 3.02) (p := 0.157995)
    (e := 0.026032) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour23 (hl : 7 ≤ R) (hr : R ≤ 7.24) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six (by linarith only [h.cutoff]) (by omega)
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceFour725 hq (by linarith only [hr])
  refine h.compare_four (s := 0.07712) (c := 0.960666) (W := 3.26) (p := 0.16717)
    (e := 0.028173) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour24 (hl : 7.24 ≤ R) (hr : R ≤ 7.5) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six (by linarith only [h.cutoff]) (by omega)
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceFour750 hq (by linarith only [hr])
  refine h.compare_four (s := 0.08) (c := 0.959166) (W := 3.52) (p := 0.176919)
    (e := 0.030533) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour25 (hl : 7.5 ≤ R) (hr : R ≤ 7.88) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six (by linarith only [h.cutoff]) (by omega)
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceFour800 hq (by linarith only [hr])
  refine h.compare_four (s := 0.084025) (c := 0.957065) (W := 3.9) (p := 0.190846)
    (e := 0.034059) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

private lemma caseFour26 (hl : 7.88 ≤ R) (hr : R ≤ 8) :
    Stable k 0.70 := by
  have hh : Physical k 0.027 := physical_six (by linarith only [h.cutoff]) (by omega)
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  have he := h.priceFour800 hq (by linarith only [hr])
  refine h.compare_four (s := 0.085255) (c := 0.956423) (W := 4.02) (p := 0.195171)
    (e := 0.035192) hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh he ?_
  all_goals first | norm_num1; done | linarith only [hl]

lemma stableFour : Stable k 0.70 := by
  have low : 3.98 ≤ R := h.lower (by norm_num) (by norm_num)
  rcases le_total R 4.15 with ht|ht0
  · exact h.caseFour0 hq low ht
  rcases le_total R 4.23 with ht|ht1
  · exact h.caseFour1 hq ht0 ht
  rcases le_total R 4.3 with ht|ht2
  · exact h.caseFour2 hq ht1 ht
  rcases le_total R 4.36 with ht|ht3
  · exact h.caseFour3 hq ht2 ht
  rcases le_total R 4.46 with ht|ht4
  · exact h.caseFour4 hq ht3 ht
  rcases le_total R 4.5 with ht|ht5
  · exact h.caseFour5 hq ht4 ht
  rcases le_total R 4.54 with ht|ht6
  · exact h.caseFour6 hq ht5 ht
  rcases le_total R 4.61 with ht|ht7
  · exact h.caseFour7 hq ht6 ht
  rcases le_total R 4.73 with ht|ht8
  · exact h.caseFour8 hq ht7 ht
  rcases le_total R 4.8 with ht|ht9
  · exact h.caseFour9 hq ht8 ht
  rcases le_total R 4.85 with ht|ht10
  · exact h.caseFour10 hq ht9 ht
  rcases le_total R 4.95 with ht|ht11
  · exact h.caseFour11 hq ht10 ht
  rcases le_total R 5.15 with ht|ht12
  · exact h.caseFour12 hq ht11 ht
  rcases le_total R 5.36 with ht|ht13
  · exact h.caseFour13 hq ht12 ht
  rcases le_total R 5.5 with ht|ht14
  · exact h.caseFour14 hq ht13 ht
  rcases le_total R 5.67 with ht|ht15
  · exact h.caseFour15 hq ht14 ht
  rcases le_total R 5.8 with ht|ht16
  · exact h.caseFour16 hq ht15 ht
  rcases le_total R 5.92 with ht|ht17
  · exact h.caseFour17 hq ht16 ht
  rcases le_total R 6.19 with ht|ht18
  · exact h.caseFour18 hq ht17 ht
  rcases le_total R 6.3 with ht|ht19
  · exact h.caseFour19 hq ht18 ht
  rcases le_total R 6.4 with ht|ht20
  · exact h.caseFour20 hq ht19 ht
  rcases le_total R 6.63 with ht|ht21
  · exact h.caseFour21 hq ht20 ht
  rcases le_total R 7 with ht|ht22
  · exact h.caseFour22 hq ht21 ht
  rcases le_total R 7.24 with ht|ht23
  · exact h.caseFour23 hq ht22 ht
  rcases le_total R 7.5 with ht|ht24
  · exact h.caseFour24 hq ht23 ht
  rcases le_total R 7.88 with ht|ht25
  · exact h.caseFour25 hq ht24 ht
  exact h.caseFour26 hq ht25 h.hi

end SparseData

theorem uniform_four (he : EvenForm k) (hd : 600 ≤ mass k)
    (hq : odds k = 4) (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) :
    Stable k 0.70 := by
  have hp : 0 < mass k := by linarith
  have hlo : 1 ≤ ratio k := by
    have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => int_sq_gap (k i)
    apply (le_div_iff₀ hp).mpr
    rw [one_mul,mass,dot_self_eq]
    exact hl
  have h : SparseData k (ratio k) 600 4 :=
    ⟨⟨by linarith,he,(div_mul_cancel₀ _ hp.ne').symm,hlo,(div_le_iff₀ hp).mpr hr⟩,
      hd,by norm_num,by exact_mod_cast hq.le⟩
  exact h.stableFour hq

end Halfspace.Two.Test
