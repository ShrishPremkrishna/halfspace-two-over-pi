import Half.TestLattice

/-! # Bounding a lattice projection with a threshold price

Beyond the first copy of an integer coefficient, the quadratic cost
increases by at least three. This is why a single excess charge per
coordinate suffices, even when several periods have been crossed.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {b : Fin n → ℝ} {h q J : ℝ}

lemma lattice_charge {x : ℝ} (hq : 0 ≤ q) (hx : |x| ≤ 3*q) (m : ℤ) :
    |x*m| ≤ q*(m:ℝ)^2 + max 0 (|x|-q) := by
  by_cases hm : m = 0
  · simp [hm]
  have he : |(m:ℝ)| = 1 ∨ 2 ≤ |(m:ℝ)| := by
    have h : |m| = 1 ∨ 2 ≤ |m| := by have := Int.one_le_abs hm; omega
    exact_mod_cast h
  rw [abs_mul,← sq_abs (m:ℝ)]
  rcases he with he|he
  · rw [he]
    linarith only [le_max_right (0:ℝ) (|x|-q)]
  have hp := mul_le_mul_of_nonneg_right hx (show 0 ≤ |(m:ℝ)|-1 by linarith)
  have hm' := mul_nonneg hq (mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ |(m:ℝ)|-1 by linarith))
  linarith only [hp,hm',le_max_right (0:ℝ) (|x|-q)]

def PriceCap (b : Fin n → ℝ) (J h : ℝ) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q ≤ h/2 ∧ (∀ i, |b i| ≤ 3*q) ∧
    (∑ i, max 0 (|b i|-q)) ≤ J*(h/2-q)

lemma PriceCap.project (hp : PriceCap b J h) (m : Fin n → ℤ) (hj : J ≤ mass m) :
    |dot b (vec m)| ≤ mass m * h/2 := by
  obtain ⟨q,hq,hq',hb,hs⟩ := hp
  have he : |dot b (vec m)| ≤ ∑ i, (q * (vec m i)^2 + max 0 (|b i|-q)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => lattice_charge hq (hb i) (m i))
  rw [sum_add_distrib,← mul_sum,← dot_self_eq,← show mass m = dot (vec m) (vec m) from rfl] at he
  linarith only [he,hs,mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hq')]

lemma PriceCap.mono (hp : PriceCap b J h) {K H : ℝ} (hj : J ≤ K) (hh : h ≤ H)
    (hk : 0 ≤ K) : PriceCap b K H := by
  obtain ⟨q,hq,hq',hb,hs⟩ := hp
  exact ⟨q,hq,by linarith,hb,hs.trans (mul_le_mul hj (by linarith)
    (sub_nonneg.mpr hq') hk)⟩

end
end Halfspace.Two.Test
