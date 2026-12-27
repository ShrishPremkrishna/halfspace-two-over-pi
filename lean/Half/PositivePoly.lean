import Half.LoneLaw

/-! # A coefficient test on the nonnegative orthant

Use Lean's packed commutative-ring normalizer. Only the degree and
coefficient checks are performed by reduction in the kernel. -/

namespace Halfspace.Two.Poly
open Lean.Grind.CommRing
noncomputable section

def good : PPoly → Bool
  | .num k => decide (0 ≤ k)
  | .add k _ _ p => decide (0 ≤ k) && good p

def check (e : Expr) := decide (e.degB_k < 64) && good (e.toPP_k 64)

lemma mono_nn (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (i v : ℕ) :
    0 ≤ PPoly.monDenote f 64 i v := by
  induction v using Nat.strongRecOn generalizing i with
  | _ v ih =>
    by_cases hv : v = 0
    · rw [hv,PPoly.monDenote_zero]; norm_num
    rw [PPoly.monDenote_eq f (by decide : 1 < 64)]
    exact mul_nonneg (pow_nonneg (hf _) _) (ih _ (Nat.div_lt_self (by omega) (by decide)) _)

lemma sound (e : Expr) (he : check e = true) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ e.denoteF f := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp he
  rw [← Expr.denote_toPP_k f 64 (by decide) e (of_decide_eq_true hd)]
  generalize e.toPP_k 64 = p at *
  induction p with
  | num k =>
    simp only [good,decide_eq_true_eq] at h
    change 0 ≤ (k:ℝ)
    exact_mod_cast h
  | add k d v p ih =>
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    change 0 ≤ (k:ℝ) * PPoly.monDenote f 64 0 v + p.denote f 64
    exact add_nonneg (mul_nonneg (by exact_mod_cast h.1) (mono_nn f hf _ _)) (ih h.2)

lemma eval_sub (f : ℕ → ℝ) (x y : Expr) :
    (Expr.sub x y).denoteF f = x.denoteF f - y.denoteF f := rfl

end
end Halfspace.Two.Poly
