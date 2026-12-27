import Half.TestHighPrices

/-! # All fourth ratios from 4.2 through eight with at least 24 odd entries -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {k : Fin n → ℤ} {R : ℝ}

namespace HighData
variable (h : HighData k R) (hq : 24 ≤ odds k)
include h hq

private lemma through440 (hl : 4.2 ≤ R) (hr : R ≤ 4.4) : Stable k 0.70 := by
  have ha : ArcPrice k 1.3 0.006613 := price44 h.large hq (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  refine h.high_test (J := 0.4345) (B := 0.18756+0.03882+0.0045) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha (h.first_shift (by linarith only [hr]) ha) ?_ ?_
  · intro v ho hv
    apply h.cost (s := 1.87264) (c := 0.94511) hl hr _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  linarith only [hl]

private lemma through470 (hl : 4.4 ≤ R) (hr : R ≤ 4.7) : Stable k 0.70 := by
  have ha : ArcPrice k 1.3 0.010468 := price50 h.large hq (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  refine h.high_test (J := 0.4345) (B := 0.1997+0.04326+0.0045) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha (h.first_shift (by linarith only [hr]) ha) ?_ ?_
  · intro v ho hv
    apply h.cost (s := 1.95226) (c := 0.9427) hl hr _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  linarith only [hl]

private lemma through500 (hl : 4.7 ≤ R) (hr : R ≤ 5) : Stable k 0.70 := by
  have ha : ArcPrice k 1.3 0.010468 := price50 h.large hq (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  refine h.high_test (J := 0.4345) (B := 0.21123+0.04784+0.0045) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha (h.first_shift (by linarith only [hr]) ha) ?_ ?_
  · intro v ho hv
    apply h.cost (s := 2.02871) (c := 0.94039) hl hr _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  linarith only [hl]

private lemma through535 (hl : 5 ≤ R) (hr : R ≤ 5.35) : Stable k 0.70 := by
  have ha : ArcPrice k 1.1 0.007607 := price55 h.large hq (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  refine h.high_test (J := 0.5535) (B := 0.22452+0.05339+0.0045) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha (h.last_shift ha) ?_ ?_
  · intro v ho hv
    apply h.cost (s := 2.11437) (c := 0.93779) hl hr _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  linarith only [hl]

private lemma through575 (hl : 5.35 ≤ R) (hr : R ≤ 5.75) : Stable k 0.70 := by
  have ha : ArcPrice k 1.1 0.020376 := price68 h.large hq (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  refine h.high_test (J := 0.5535) (B := 0.23931+0.05998+0.0045) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha (h.last_shift ha) ?_ ?_
  · intro v ho hv
    apply h.cost (s := 2.20815) (c := 0.93493) hl hr _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  linarith only [hl]

private lemma through650 (hl : 5.75 ≤ R) (hr : R ≤ 6.5) : Stable k 0.70 := by
  have ha : ArcPrice k 1.1 0.020376 := price68 h.large hq (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  refine h.high_test (J := 0.5535) (B := 0.267+0.07304+0.0045) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha (h.last_shift ha) ?_ ?_
  · intro v ho hv
    apply h.cost (s := 2.37389) (c := 0.92987) hl hr _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  linarith only [hl]

private lemma through750 (hl : 6.5 ≤ R) (hr : R ≤ 7.5) : Stable k 0.70 := by
  have ha : ArcPrice k 1.1 0.0451 := price75 h.large hq (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  refine h.high_test (J := 0.5535) (B := 0.3015+0.09187+0.0045) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha (h.last_shift ha) ?_ ?_
  · intro v ho hv
    apply h.cost (s := 2.57818) (c := 0.92358) hl hr _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  linarith only [hl]

private lemma through790 (hl : 7.5 ≤ R) (hr : R ≤ 7.9) : Stable k 0.70 := by
  have ha : ArcPrice k 1.1 0.097217 := price79 h.large hq (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  refine h.high_test (J := 0.5535) (B := 0.31206+0.09984+0.0045) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha (h.last_shift ha) ?_ ?_
  · intro v ho hv
    apply h.cost (s := 2.65545) (c := 0.92119) hl hr _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  linarith only [hl]

private lemma through800 (hl : 7.9 ≤ R) (hr : R ≤ 8) : Stable k 0.70 := by
  have ha : ArcPrice k 1.1 0.12262 := price80 h.large hq (by
    rw [h.fourth]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) h.pos.le)
  refine h.high_test (J := 0.5535) (B := 0.31404+0.10187+0.0045) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha (h.last_shift ha) ?_ ?_
  · intro v ho hv
    apply h.cost (s := 2.67442) (c := 0.92061) hl hr _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  linarith only [hl]

theorem stable (hl : 4.2 ≤ R) : Stable k 0.70 := by
  rcases le_total R 4.4 with hr|h1
  · exact h.through440 hq hl hr
  rcases le_total R 4.7 with hr|h2
  · exact h.through470 hq h1 hr
  rcases le_total R 5 with hr|h3
  · exact h.through500 hq h2 hr
  rcases le_total R 5.35 with hr|h4
  · exact h.through535 hq h3 hr
  rcases le_total R 5.75 with hr|h5
  · exact h.through575 hq h4 hr
  rcases le_total R 6.5 with hr|h6
  · exact h.through650 hq h5 hr
  rcases le_total R 7.5 with hr|h7
  · exact h.through750 hq h6 hr
  rcases le_total R 7.9 with hr|h8
  · exact h.through790 hq h7 hr
  exact h.through800 hq h8 h.hi

end HighData

theorem uniform_high (he : EvenForm k) (hd : 308 ≤ mass k) (hq : 24 ≤ odds k)
    (hl : 4.2*mass k ≤ ∑ i, vec k i ^ 4) (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) :
    Stable k 0.70 := by
  have hp : 0 < mass k := by linarith
  have hlo : 4.2 ≤ ratio k := (le_div_iff₀ hp).mpr hl
  have h : HighData k (ratio k) := ⟨hd,he,(div_mul_cancel₀ _ hp.ne').symm,
    by linarith only [hlo],(div_le_iff₀ hp).mpr hr⟩
  exact h.stable hq hlo

end Halfspace.Two.Test
