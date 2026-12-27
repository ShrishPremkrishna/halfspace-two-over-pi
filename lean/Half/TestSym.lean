import Half.TestRows

/-! # Change the Gram matrix without changing the quartic

One may add any multiple of the forbidden linear direction and
redistribute a monomial among its pairings. The check is equality of
symmetrized coefficients, with all 24 orders including repetitions. -/
namespace Halfspace.Two.Test
open Finset
noncomputable section
variable {n : ℕ} (v : Fin n → ℝ)

def rev₁ (Q : Four n) : Four n := fun i j l s => Q j i l s
def rev₂ (Q : Four n) : Four n := fun i j l s => Q i l j s
def rev₃ (Q : Four n) : Four n := fun i j l s => Q i j s l
def transpose (Q : Four n) : Four n := fun i j l s => Q l s i j

/-- Sum both orders within each pair, both orders of the two pairs
and then the three placements of the partner of the first slot. -/
def sym (Q : Four n) : Four n :=
  let A := Q + rev₁ Q
  let B := A + rev₃ A
  let C := B + transpose B
  C + rev₂ C + rev₃ (rev₂ C)

lemma eval_rev₁ (Q : Four n) : eval₄ v (rev₁ Q) = eval₄ v Q := by
  unfold eval₄ rev₁
  rw [sum_comm]
  simp only [mul_comm (v _) (v _)]

lemma eval_rev₂ (Q : Four n) : eval₄ v (rev₂ Q) = eval₄ v Q := by
  unfold eval₄ rev₂
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro s _
  ring

lemma eval_rev₃ (Q : Four n) : eval₄ v (rev₃ Q) = eval₄ v Q := by
  unfold eval₄ rev₃
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [mul_comm (v _) (v _)]

lemma eval_transpose (Q : Four n) : eval₄ v (transpose Q) = eval₄ v Q := by
  unfold eval₄ transpose
  rw [swap_pairs]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro s _
  ring

lemma eval_add (Q R : Four n) :
    eval₄ v (Q+R) = eval₄ v Q + eval₄ v R := by
  simp only [eval₄, Pi.add_apply, add_mul, sum_add_distrib]

lemma eval_sym (Q : Four n) : eval₄ v (sym Q) = 24 * eval₄ v Q := by
  simp only [sym, eval_add, eval_rev₁, eval_rev₂, eval_rev₃, eval_transpose]
  ring

abbrev Three (n : ℕ) := Fin n → Fin n → Fin n → ℝ
def shift (w : Fin n → ℝ) (R : Three n) : Four n :=
  fun i j l s => w i * R j l s

lemma eval_shift {w : Fin n → ℝ} (R : Three n) (ho : dot w v = 0) :
    eval₄ v (shift w R) = 0 := by
  have h : eval₄ v (shift w R) =
      dot w v * (∑ j, ∑ l, ∑ s, R j l s * v j * (v l * v s)) := by
    unfold eval₄ shift dot
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro s _
    ring
  rw [h, ho, zero_mul]

/-- A comparison on ordered rows suffices for the homogeneous polynomial
in Test.stable. d is any representative of the residual drift on kᗮ. -/
theorem quartic_of_rows {k : Fin n → ℤ} {A : Mat n} {Q : Four n}
    {g u h L : ℝ} {d : Fin n → ℝ} {R : Three n}
    (he : sym Q = sym (directTensor k g u h L d + shift (vec k) R))
    (ha : ∀ i j, 0 < A i j) (hs : ∀ i j l s, Q i j l s = Q l s i j)
    (hr : ∀ i j, 0 ≤ ∑ l, ∑ s, pay A Q i j l s)
    (hd : ∀ i, 0 < ∑ l, ∑ s, pay A Q i i l s)
    (ho : dot (vec k) v = 0) (hv : 0 < dot v v) :
    0 < quartic g u h L (dot v v) (dot d v) (moment k v 2) (moment k v 4) := by
  have hp := rows_pos ha hs hr hd hv
  have hh := congrArg (eval₄ v) he
  rw [eval_sym, eval_sym, eval_add, eval_shift _ _ ho, eval_direct] at hh
  linarith only [hp, hh]

end
end Halfspace.Two.Test
