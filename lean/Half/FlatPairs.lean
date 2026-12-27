import Half.FlatTilt
import Half.YbExtract
import Half.YcTrials

/-! # Switch-safe radii for the four types of pairs -/
namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a c : Fin n → ℝ} {b d : Fin q → ℝ} {i j : Fin n} {k l : Fin q}
variable {s t r L A B μ z p : ℝ}

lemma unitC_full (hn : 6 ≤ n) (hs : s = 1 ∨ s = -1) (x : Cube n) :
    |lin (unitC i s) x| ≤ 1 + |level x|/6 := by
  have he : lin (unitC i s) x = s*sg (x i) - s/n * level x := by
    rw [level, lin, lin]
    simp only [unitC, sub_mul, sum_sub_distrib, ← mul_sum, one_mul]
    rw [← lin, lin_at]
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_sg, abs_mul, abs_div, show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,
    abs_of_nonneg (Nat.cast_nonneg _), mul_one, one_div, inv_mul_eq_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by exact_mod_cast hn))

lemma limited_of_bound (he : Even n) (h : 0.85 ≤ r) (hl : 1.15 ≤ L)
    (hc : ∀ x y, |full c d x y| ≤ 2 + |level x|/3) : Limited c d L r := by
  intro x y hx
  have h1 := mul_le_mul h hl (by norm_num) (by linarith)
  linarith only [hc x y, level_gap he x hx, mul_le_mul_of_nonneg_right h1 (abs_nonneg (level x))]

lemma limited_free (he : Even n) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hr : 0.714 ≤ r) : Limited (0 : Fin n → ℝ) (Pi.single k s + Pi.single l t) (√2) r := by
  intro x y hx
  rw [full, lin_zero, zero_add, lin_add, lin_at, lin_at]
  have h := abs_add_le (s*sg (y k)) (t*sg (y l))
  rw [abs_mul s, abs_mul t, abs_sg, abs_sg, show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,
    show |t| = 1 by rcases ht with rfl|rfl <;> norm_num] at h
  have h' : 0.714 ≤ r*√2 := by
    simpa using mul_le_mul hr (show (1:ℝ) ≤ √2 by norm_num) zero_le_one (by linarith)
  exact (mul_le_mul_of_nonneg_left (h.trans (by linarith [level_gap he x hx])) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right h' (abs_nonneg _))

lemma limited_same (hn : 6 ≤ n) (he : Even n) (hr : 0.85 ≤ r) :
    Limited (unitC i 1 + unitC j 1) (0 : Fin q → ℝ) (√(2-4/(n:ℝ))) r := by
  apply limited_of_bound he hr
  · have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
    apply le_sqrt_of_sq_le
    have h : 4/(n:ℝ) ≤ 4/6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
    linarith
  intro x y
  rw [full, lin_zero, add_zero, lin_add]
  refine (abs_add_le _ _).trans ?_
  linarith [unitC_full (i := i) hn (Or.inl rfl) x, unitC_full (i := j) hn (Or.inl rfl) x]

lemma limited_opposite (hn : 6 ≤ n) (he : Even n) (hr : 0.85 ≤ r) :
    Limited (unitC i 1 - unitC j 1) (0 : Fin q → ℝ) (√2) r := by
  apply limited_of_bound he hr (le_sqrt_of_sq_le (by norm_num))
  intro x y
  rw [full, lin_zero, add_zero, lin_sub]
  refine (abs_sub _ _).trans ?_
  linarith [unitC_full (i := i) hn (Or.inl rfl) x, unitC_full (i := j) hn (Or.inl rfl) x]

lemma limited_mixed (hn : 6 ≤ n) (he : Even n) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (hr : 0.85 ≤ r) :
    Limited (unitC i s) (Pi.single k t) (√(2-1/(n:ℝ))) r := by
  apply limited_of_bound he hr
  · have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
    apply le_sqrt_of_sq_le
    have h : 1/(n:ℝ) ≤ 1/6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
    linarith
  intro x y
  rw [full, lin_at]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_sg, show |t| = 1 by rcases ht with rfl|rfl <;> norm_num]
  linarith [unitC_full (i := i) hn hs x, abs_nonneg (level x)]

lemma Deficit.fixed (h : Deficit a b μ) (data : PairData c d L A B)
    (hn : 4 ≤ n) (he : Even n) (hr : 0 ≤ r) (hr' : r^2 ≤ 1)
    (hb : 0 ≤ B) (hm : μ ≤ r*A+√(1-r^2)*B) (hs : Limited c d L r) :
    |dot a c + dot b d| < r*L := by
  have ht : r^2+√(1-r^2)^2 = 1 := by rw [sq_sqrt (sub_nonneg.mpr hr')]; ring
  exact h.exclude data hn he hr ht hr (sqrt_nonneg _) ht hb hm hm hs

lemma Deficit.clipped (h : Deficit a b μ) (data : PairData c d (√s) A B)
    (hn : 6 ≤ n) (he : Even n) (trial : Trial s A B z μ)
    (ha : p ≤ A) (hb : t ≤ B) (ht : 0 ≤ t) (hm : μ ≤ 0.85*p+0.526*t)
    (hs : Limited c d (√s) 0.85) :
    |dot a c + dot b d| < z := by
  obtain ⟨r,v,hr,_,hv,hz,hl⟩ := trial
  have hσ : 0.526 ≤ √(1-(0.85:ℝ)^2) := le_sqrt_of_sq_le (by norm_num)
  have hu : (0.85:ℝ)^2 + √(1-(0.85:ℝ)^2)^2 = 1 := by rw [sq_sqrt (by norm_num)]; norm_num
  exact lt_of_lt_of_le (h.exclude data (by omega) he hr hv (by norm_num) (sqrt_nonneg _) hu
    (ht.trans hb) hl (hm.trans (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
      (mul_le_mul hσ hb ht (sqrt_nonneg _)))) hs) hz

lemma Deficit.large (h : Deficit a b (√0.51)) (data : PairData c d L A B)
    (hn : 12 ≤ n) (he : Even n) (ha : 0.69 ≤ A) (hb : 0.20 ≤ B)
    (hs : Limited c d L 0.962) :
    |dot a c + dot b d| < 0.962*L := by
  apply h.fixed data (by omega) he (by norm_num) (by norm_num) (by linarith) _ hs
  have ht : 0.27 ≤ √(1-(0.962:ℝ)^2) := le_sqrt_of_sq_le (by norm_num)
  exact le_trans (show √0.51 ≤ (0.962:ℝ)*0.69+0.27*0.20 from sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num)) (mul_le_mul ht hb (by norm_num) (sqrt_nonneg _)))

end
end Halfspace.Y
