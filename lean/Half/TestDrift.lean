import Half.TestInt

/-! # Charging the whole residual drift by a Euclidean bound

This removes the rank-one drift matrix from the numerical comparison.
A nonzero auxiliary function can still be used to reduce its norm. -/
namespace Halfspace.Two.Test
open Finset Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v d : Fin n → ℝ} {f : Cube n → ℝ}

def strictVec (k : Fin n → ℤ) (i : Fin n) :=
  Ex fun x => Real.sign (lin (vec k) x) * sg (x i)

def auxVec (k : Fin n → ℤ) (f : Cube n → ℝ) (i : Fin n) :=
  cond k fun x => f x * sg (x i)

def residual (k : Fin n → ℤ) (f : Cube n → ℝ) (c : ℝ) : Fin n → ℝ :=
  (prob k)⁻¹ • strictVec k - auxVec k f - c • vec k

lemma residual_dot (c : ℝ) (ho : dot (vec k) v = 0) :
    dot (residual k f c) v = drift k v / prob k - aux k f v := by
  have he : aux k f v = dot v (auxVec k f) := by
    simp only [aux, auxVec, lin, mul_sum, dot]
    rw [cond_sum]
    apply sum_congr rfl
    intro i _
    rw [← cond_mul]
    congr 1
    funext x
    ring
  rw [residual, dot_sub_left, dot_sub_left, dot_smul_left, dot_smul_left, ho,
    mul_zero, sub_zero, drift, Ex_mul_lin, he, dot_comm (strictVec k),
    dot_comm (auxVec k f), div_eq_inv_mul]
  rfl

lemma quartic_charge {u g h L E J : ℝ} (hu : 0 < u) (hdr : dot d d ≤ u^2) :
    quartic (g+u/2) u h L (dot v v) 0 E J ≤
      quartic g u h L (dot v v) (dot d v) E J := by
  have he : dot d v ^ 2 / (2*u) ≤ u/2*dot v v := by
    rw [div_le_iff₀ (by positivity : 0 < 2*u)]
    exact (dot_cs d v).trans ((mul_le_mul_of_nonneg_right hdr (dot_self_nonneg v)).trans
      (by apply le_of_eq; ring))
  unfold quartic
  rw [zero_pow (by decide : 2 ≠ 0), zero_div]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (by linarith only [he])
    (dot_self_nonneg v)) le_rfl

theorem stable_of_charge {r t g h u b z c : ℝ} {a : Weights n} {q : Gram n} {R : Three n}
    (hd : 0 < mass k) (hp : 0 < prob k) (hr : 0 ≤ r) (ht : r ≤ t)
    (hs : √((mass k + t^2)*(2/π)) < F (vec k) + t*(prob k*g))
    (hh : 0 < h) (hu : 0 < u) (hb : b ≤ 1) (hf : ∀ x, |f x| ≤ b)
    (hdr : dot (residual k f c) (residual k f c) ≤ u^2)
    (hz : 0 < z) (hc : checkRows a q = true)
    (he : sym (gramReal q z) =
      sym (directTensor k (g+u/2) u h (coeff b h) 0 + shift (vec k) R)) : Stable k r := by
  apply stable hd hp hr ht hs hh hu hb hf
  intro v ho hv
  rw [← residual_dot c ho]
  obtain ⟨ha, hq, hn, hdiag⟩ := rows_of_check hz hc
  have hpos := quartic_of_rows v he ha hq hn hdiag ho hv
  rw [dot_zero_left] at hpos
  exact hpos.trans_le (quartic_charge hu hdr)

end
end Halfspace.Two.Test
