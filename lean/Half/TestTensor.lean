import Half.TestQuartic

/-! # Ordered tensor formulas for the direct test

Use a pair of ordered coordinates as the row of a quadratic form on
products vᵢvⱼ. Repeated indices are retained, so the same formulas work
for singleton groups and free coordinates. -/
namespace Halfspace.Two.Test
open Finset
noncomputable section
variable {n : ℕ} (k : Fin n → ℤ) (v : Fin n → ℝ)

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
abbrev Four (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def eval₂ (A : Mat n) :=
  ∑ i, ∑ j, A i j * (v i * v j)

def eval₄ (T : Four n) :=
  ∑ i, ∑ j, ∑ l, ∑ s, T i j l s * (v i * v j) * (v l * v s)

def idMat (n : ℕ) : Mat n := fun i j => if i = j then 1 else 0

def cov (k : Fin n → ℤ) : Mat n :=
  fun i j => cond k fun x => sg (x i) * sg (x j)

def joint (k : Fin n → ℤ) : Four n :=
  fun i j l s => cond k fun x => (sg (x i) * sg (x j)) * (sg (x l) * sg (x s))

lemma cond_sum {ι : Type*} [Fintype ι] (f : ι → Cube n → ℝ) :
    cond k (fun x => ∑ i, f i x) = ∑ i, cond k (f i) := by
  unfold cond ties
  rw [← sum_div, ← Ex_sum]
  congr 1
  apply Ex_congr
  intro x
  split <;> simp_all

lemma eval_id : eval₂ v (idMat n) = dot v v := by simp [eval₂, idMat, dot]

lemma eval_rank (d : Fin n → ℝ) :
    eval₂ v (fun i j => d i * d j) = dot d v ^ 2 := by
  rw [dot, sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

lemma eval_cov : eval₂ v (cov k) = moment k v 2 := by
  have he (x : Cube n) : lin v x ^ 2 =
      ∑ i, ∑ j, (v i * v j) * (sg (x i) * sg (x j)) := by
    rw [lin, sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp only [moment, he, cond_sum, cond_mul, eval₂, cov, mul_comm]

lemma eval_joint : eval₄ v (joint k) = moment k v 4 := by
  have he (x : Cube n) : lin v x ^ 4 =
      ∑ i, ∑ j, ∑ l, ∑ s, ((v i * v j) * (v l * v s)) *
        ((sg (x i) * sg (x j)) * (sg (x l) * sg (x s))) := by
    rw [lin, show 4 = 2+2 from rfl, pow_add, sq]
    simp only [sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro s _
    ring
  simp only [moment, he, cond_sum, cond_mul, eval₄, joint]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro s _
  ring

lemma eval_product (A B : Mat n) :
    eval₄ v (fun i j l s => A i j * B l s) = eval₂ v A * eval₂ v B := by
  rw [mul_comm (eval₂ v A)]
  unfold eval₄ eval₂
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro s _
  ring

def directMatrix (g u h L : ℝ) (d : Fin n → ℝ) : Mat n :=
  fun i j => 3*L*h^2*cov k i j - (g+u/2)*idMat n i j - (d i*d j)/(2*u)

def directTensor (g u h L : ℝ) (d : Fin n → ℝ) : Four n :=
  fun i j l s => directMatrix k g u h L d i j * idMat n l s - L * joint k i j l s

lemma eval_direct (g u h L : ℝ) (d : Fin n → ℝ) :
    eval₄ v (directTensor k g u h L d) =
      quartic g u h L (dot v v) (dot d v) (moment k v 2) (moment k v 4) := by
  have h₂ : eval₂ v (directMatrix k g u h L d) =
      3*L*h^2*moment k v 2 - (g+u/2)*dot v v - (dot d v)^2/(2*u) := by
    rw [← eval_cov, ← eval_id, ← eval_rank]
    simp only [eval₂, directMatrix, sub_mul, div_mul_eq_mul_div, mul_assoc,
      sum_sub_distrib, sum_div, mul_sum]
  have h₄ : eval₄ v (directTensor k g u h L d) =
      eval₄ v (fun i j l s => directMatrix k g u h L d i j * idMat n l s) -
        L * eval₄ v (joint k) := by
    simp only [eval₄, directTensor, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  rw [h₄, eval_product, h₂, eval_id, eval_joint, quartic]

end
end Halfspace.Two.Test
