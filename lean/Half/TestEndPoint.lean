import Half.TestLowData

/-! # Lower bounds at the reflected endpoint

The nearest lattice translate is expressed in units of π/2; its
parity is the parity of the weight. The odd correction is used only
when it is nonnegative. No identity for an unclipped distance is
assumed after a crossing.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {u t : ℝ}

lemma dpi_small (ht : |t| ≤ π/2) : |t| ≤ dpi t := by
  let j := round (t/π)
  change |t| ≤ |t-π*j|
  by_cases hj : j = 0
  · simp [hj]
  have hp : π ≤ |π*j| := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact le_mul_of_one_le_right pi_pos.le (by exact_mod_cast Int.one_le_abs hj)
  have he := abs_sub t (t-π*j)
  rw [sub_sub_cancel] at he
  linarith

lemma dpi_reflect (m : ℤ) (hu : 0 ≤ u) :
    (m%2 = 1 → π/2-u*|(m:ℝ)| ≤ dpi ((π/2-u)*m)) ∧
    (u*|(m:ℝ)| ≤ π/2 → (m%2 = 1 → u*|(m:ℝ)| ≤ π/4) →
      u*|(m:ℝ)| ≤ dpi ((π/2-u)*m)) := by
  let j := round (((π/2-u)*m)/π)
  let p := m-2*j
  have he : dpi ((π/2-u)*m) = |π/2*p-u*m| := by
    change |(π/2-u)*m-π*j| = _
    unfold p
    push_cast
    congr 1
    ring
  have hh := abs_add_le (π/2*p-u*m) (u*m)
  rw [sub_add_cancel,abs_mul (π/2),abs_of_pos (by positivity : 0 < π/2),
    abs_mul u,abs_of_nonneg hu] at hh
  rw [he]
  constructor
  · intro hm
    have hn : 1 ≤ |(p:ℝ)| := by
      exact_mod_cast Int.one_le_abs (show p ≠ 0 by unfold p; omega)
    linarith only [hh,mul_le_mul_of_nonneg_left hn pi_pos.le]
  intro ha hb
  by_cases hp : p = 0
  · simp [hp,abs_mul,abs_of_nonneg hu]
  by_cases hm : m%2 = 1
  · have hn : 1 ≤ |(p:ℝ)| := by exact_mod_cast Int.one_le_abs hp
    linarith only [hh,mul_le_mul_of_nonneg_left hn pi_pos.le,hb hm]
  have hn : 2 ≤ |(p:ℝ)| := by
    have h : 2 ≤ p.natAbs := by unfold p at *; omega
    simpa using (show (2:ℝ) ≤ p.natAbs by exact_mod_cast h)
  linarith only [hh,mul_le_mul_of_nonneg_left hn pi_pos.le,ha]

def baseline (M x : ℝ) := (M*x^2-x^4)/(M-1)

lemma baseline_le (m : ℤ) {M : ℝ} (hM : 1 < M) : baseline M m ≤ (m:ℝ)^2 := by
  rw [baseline,div_le_iff₀ (by linarith)]
  linarith only [int_sq_gap m]

lemma baseline_zero (m : ℤ) {M : ℝ} (hM : 1 < M) (hm : M ≤ (m:ℝ)^2) :
    baseline M m ≤ 0 := by
  rw [baseline,div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (m:ℝ))]

lemma baseline_reflect (m : ℤ) (hu : 0 ≤ u) {M : ℝ} (hM : 1 < M)
    (hs : (m:ℝ)^2 < M → u*|(m:ℝ)| ≤ π/2 ∧ (m%2 = 1 → u*|(m:ℝ)| ≤ π/4)) :
    baseline M m * u^2 ≤ dpi ((π/2-u)*m)^2 := by
  rcases lt_or_ge ((m:ℝ)^2) M with hm|hm
  · have h := (dpi_reflect m hu).2 (hs hm).1 (hs hm).2
    have he := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,sq_abs] at he
    linarith only [he,mul_le_mul_of_nonneg_right (baseline_le m hM) (sq_nonneg u)]
  exact (mul_nonpos_of_nonpos_of_nonneg (baseline_zero m hM hm)
    (sq_nonneg u)).trans (sq_nonneg _)

lemma odd_extra (m : ℤ) (hu : 0 ≤ u) {M : ℝ} (hM : 1 < M)
    (hm : m%2 = 1) (hb : baseline M m*u^2 ≤ dpi ((π/2-u)*m)^2) :
    baseline M m*u^2 + π^2/4 - π*u*|(m:ℝ)| ≤ dpi ((π/2-u)*m)^2 := by
  rcases le_total (u*|(m:ℝ)|) (π/2) with he|he
  · have hs := pow_le_pow_left₀ (sub_nonneg.mpr he) ((dpi_reflect m hu).1 hm) 2
    rw [sub_sq,mul_pow u,sq_abs] at hs
    linarith only [hs,mul_le_mul_of_nonneg_right (baseline_le m hM) (sq_nonneg u)]
  linarith only [hb,mul_le_mul_of_nonneg_left he pi_pos.le,sq_nonneg π]

end
end Halfspace.Two.Test
