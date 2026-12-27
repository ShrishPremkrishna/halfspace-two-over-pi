import Half.CountStrict

/-! # Two-step bounds in the continued fraction for the tie ratio -/
namespace Halfspace.Two.Count.Box
noncomputable section

def f (M h y : ℝ) := (10*M-15-(4*h+6)*y)/(4*M+4*h-10-4*y)

def u (M : ℝ) : ℕ → ℝ
  | 0 => 5/2
  | 1 => 5/2
  | n+2 => f M (n+2) (u M (n+1))

def den (M h y : ℝ) := (4*(M+2*h)-2)*(M+2*h-y)-6*M+3
def x (M h y : ℝ) := 4*(M+2*h-y)/den M h y

variable {M h y z : ℝ}

lemma fd (hm : 4 ≤ M) (hh : 2 ≤ h) (hy : y ≤ 5/2) :
    0 < 4*M+4*h-10-4*y := by linarith

lemma anti (hm : 4 ≤ M) (hh : 2 ≤ h) (hy : y ≤ z) (hz : z ≤ 5/2) :
    f M h z ≤ f M h y := by
  rw [f,f,div_le_div_iff₀ (fd hm hh hz) (fd hm hh (hy.trans hz))]
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ h-1 by linarith)
    (show 0 ≤ M+h by linarith)) (sub_nonneg.mpr hy)]

lemma stable (hm : 4 ≤ M) (hh : 2 ≤ h) (hy : -5/2 ≤ y ∧ y ≤ 5/2) :
    -5/2 ≤ f M h y ∧ f M h y ≤ 5/2 := by
  constructor
  · apply le_trans _ (anti hm hh hy.2 le_rfl)
    rw [f,le_div_iff₀ (fd hm hh le_rfl)]
    linarith
  · apply le_trans (anti hm hh hy.1 hy.2)
    rw [f,div_le_iff₀ (fd hm hh (by norm_num : (-5:ℝ)/2 ≤ 5/2))]
    linarith

lemma bounded (hm : 4 ≤ M) (n : ℕ) : -5/2 ≤ u M n ∧ u M n ≤ 5/2 := by
  induction n with
  | zero => norm_num [u]
  | succ n ih =>
    cases n with
    | zero => norm_num [u]
    | succ n => rw [u]; exact stable hm (by linarith) ih

lemma positive (hm : 5 ≤ M) (n : ℕ) : 0 ≤ u M n := by
  have hm4 : 4 ≤ M := by linarith
  induction n using Nat.twoStepInduction with
  | zero => norm_num [u]
  | one => norm_num [u]
  | more n ih _ =>
    cases n with
    | zero =>
      rw [u,u,f]
      apply div_nonneg (by linarith)
      exact (fd hm4 (by norm_num : (2:ℝ) ≤ (↑(0:ℕ)+2)) le_rfl).le
    | succ n =>
      rw [u,u]
      have hj : (2:ℝ) ≤ n+2 := by linarith
      have hk : (2:ℝ) ≤ (↑(n+1:ℕ)+2) := by push_cast; linarith
      have hb := anti hm4 hj ih (bounded hm4 (n+1)).2
      have hc := (stable hm4 hj (by norm_num : (-5:ℝ)/2 ≤ 0 ∧ (0:ℝ) ≤ 5/2)).2
      apply le_trans _ (anti hm4 hk hb hc)
      rw [f,le_div_iff₀ (fd hm4 hk hc),zero_mul,f]
      push_cast
      have hp := fd hm4 hj (by norm_num : (0:ℝ) ≤ 5/2)
      rw [sub_nonneg,← mul_div_assoc,div_le_iff₀ hp]
      nlinarith [sq_nonneg (M-5)]

lemma den_pos (hm : 4 ≤ M) (hh : 1 ≤ h) (hy : y ≤ 5/2) : 0 < den M h y := by
  unfold den
  have ht := mul_le_mul (show 20 ≤ 4*(M+2*h)-2 by linarith)
    (show M-1 ≤ M+2*h-y by linarith) (by linarith) (by linarith)
  linarith

lemma decr (hm : 4 ≤ M) (hh : 1 ≤ h) (hy : y ≤ z) (hz : z ≤ 5/2) :
    x M h y ≤ x M h z := by
  rw [x,x,div_le_div_iff₀ (den_pos hm hh (hy.trans hz)) (den_pos hm hh hz)]
  unfold den
  nlinarith only [mul_nonneg (show 0 ≤ 6*M-3 by linarith) (sub_nonneg.mpr hy)]

lemma step (hm : 4 ≤ M) (hh : 2 ≤ h) (hy : -5/2 ≤ y ∧ y ≤ 5/2) :
    (1-(h-1)*x M (h-1) y)/(M+(h-1)+(h-1)*x M (h-1) y) = x M h (f M h y) := by
  have h₁ : 1 ≤ h-1 := by linarith
  have hd := den_pos hm h₁ hy.2
  have he := den_pos hm (show 1 ≤ h by linarith) (stable hm hh hy).2
  have hp : 0 < x M (h-1) y := div_pos (by linarith) hd
  have hq : 0 < M+(h-1)+(h-1)*x M (h-1) y := by nlinarith
  rw [div_eq_iff hq.ne',x,x]
  field_simp
  have hf := div_mul_cancel₀ (10*M-15-(4*h+6)*y) (fd hm hh hy.2).ne'
  unfold den f
  generalize (10*M-15-(4*h+6)*y)/(4*M+4*h-10-4*y) = t at hf ⊢
  linear_combination (3-6*M)*hf

end
end Halfspace.Two.Count.Box
