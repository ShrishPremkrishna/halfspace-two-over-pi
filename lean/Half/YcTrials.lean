import Half.YcBounds

/-! # Rational tests for the projections in the small cases -/

namespace Halfspace.Y
open Real

def Trial (s A B k M : ℝ) : Prop :=
  ∃ r t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ r^2+t^2 = 1 ∧ r*√s ≤ k ∧ M ≤ r*A+t*B

lemma Trial.lt {s A B k M v w : ℝ} (h : Trial s A B k M) (hw : w < M)
    (hp : ∀ r t : ℝ, 0 ≤ r → 0 ≤ t → r^2+t^2 = 1 → r*√s ≤ v → r*A+t*B ≤ w) :
    v < k := by
  obtain ⟨r,t,hr,ht,he,hk,hm⟩ := h
  by_contra! hv
  exact hw.not_ge (hm.trans (hp r t hr ht he (hk.trans hv)))

private lemma trial (r t a b : ℝ) {s A B k M : ℝ}
    (hr : 0 ≤ r) (_ht : 0 ≤ t) (hb : 0 ≤ b) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (he : r^2+t^2 ≤ 1) (hd : r^2*s ≤ k^2) (hm : M ≤ r*a+t*b)
    (ha : a ≤ A) (hB : b ≤ B) : Trial s A B k M := by
  have hn : 0 ≤ 1-r^2 := by nlinarith
  have ht' : t ≤ √(1-r^2) := le_sqrt_of_sq_le (by linarith)
  refine ⟨r, √(1-r^2), hr, sqrt_nonneg _, by rw [sq_sqrt hn]; ring, ?_, ?_⟩
  · apply le_of_sq_le_sq _ hk
    rwa [mul_pow, sq_sqrt hs]
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left ha hr)
    (mul_le_mul ht' hB hb (sqrt_nonneg _)))

private lemma inv_lower {s a : ℝ} (hs : 0 < s) (ha : a^2*s ≤ 1) : a ≤ 1/√s := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ zero_le_one
  rwa [mul_pow, sq_sqrt hs.le, one_pow]

private lemma ml4 : 0.6666666 ≤ m0 4 := by unfold m0; apply le_sqrt_of_sq_le; norm_num
private lemma ml6 : 0.6928203 ≤ m0 6 := by unfold m0; apply le_sqrt_of_sq_le; norm_num
private lemma ml8 : 0.6998542 ≤ m0 8 := by unfold m0; apply le_sqrt_of_sq_le; norm_num
private lemma ml10 : 0.7027283 ≤ m0 10 := by unfold m0; apply le_sqrt_of_sq_le; norm_num

variable {n M A H R : ℕ} {e L : ℝ}

lemma SmallCase.free_trial (c : SmallCase n M A H R e L) :
    Trial 2 (1/√2) (m0 n/2) 0.911 (M/100000) := by
  cases c <;> apply trial 0.644174 0.764878 0.707106 0.346410 <;>
    first | apply inv_lower <;> norm_num | norm_num
  all_goals linarith [ml6, ml8, ml10]

lemma SmallCase.same_trial (c : SmallCase n M A H R e L) :
    Trial (2-4/(n:ℝ)) (m0 n) (n*m0 (n-2)/(2*(n-1))) (A/1000) (M/100000) := by
  cases c
  · apply trial 0.562916 0.826514 0.69282 0.399999 <;> norm_num <;> linarith [ml4,ml6]
  · apply trial 0.554401 0.832249 0.699854 0.395897 <;> norm_num <;> linarith [ml6,ml8]
  · apply trial 0.559723 0.828679 0.702728 0.388807 <;> norm_num <;> linarith [ml8,ml10]

lemma SmallCase.mixed_trial (c : SmallCase n M A H R e L) :
    Trial (2-1/(n:ℝ)) (1/√(2-1/(n:ℝ))) (m0 n/2-1/(2*(n-1))) (H/1000) (M/100000) := by
  cases c
  · apply trial 0.758489 0.651685 0.738548 0.24641 <;> first | apply inv_lower <;> norm_num | norm_num
    linarith [ml6]
  · apply trial 0.716421 0.697668 0.730296 0.278498 <;> first | apply inv_lower <;> norm_num | norm_num
    linarith [ml8]
  · apply trial 0.692104 0.721797 0.725476 0.295808 <;> first | apply inv_lower <;> norm_num | norm_num
    linarith [ml10]

end Halfspace.Y
