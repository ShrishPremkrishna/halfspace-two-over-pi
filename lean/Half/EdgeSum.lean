import Half.EdgeKernel

/-! # Two moments of an arbitrary signed partial matching -/
namespace Halfspace.Two.Edge
open Finset Y.Matching
noncomputable section

structure Band (n : ℕ) (ι : Type) where
  u : ι → Fin n
  v : ι → Fin n
  uv : ∀ i j, u i ≠ v j
  left : Function.Injective u
  right : Function.Injective v

variable {n : ℕ} {ι : Type} [Fintype ι] (p : Band n ι) {a : Fin n → ℝ}

def cost (a : Fin n → ℝ) (y z : ι → ℝ) (σ : Perm n) :=
  ∑ i, onPair a (p.u i) (p.v i) 0 (y i) (z i) σ

lemma first (ha : ∑ i, a i = 0) (hn : 2 ≤ n) (y z : ι → ℝ) :
    avg (cost p a y z) = -(∑ i, y i)*dot a a/pairs n := by
  unfold cost
  rw [eq_div_iff (pos hn).ne',mul_comm,avg_sum,mul_sum,neg_mul,sum_mul,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [pair_mean ha (p.uv i i),pairMean]
  ring

def square (a : Fin n → ℝ) (Y Z YY ZZ YZ : ℝ) :=
  YY*((dot a a)^2-quart a)/pairs n + (Y^2-YY)*(3*((dot a a)^2-2*quart a))/Marked.four n +
  (2*n*ZZ-4*Z^2)*dot a a/pairs n -
  4*YZ*cube a/pairs n + 8*(Y*Z-YZ)*cube a/(pairs n*(n-2:ℝ))

lemma both_sum (a : Fin n → ℝ) (y z : ι → ℝ) :
    (∑ i, ∑ j, off a (y i) (z i) (y j) (z j)) =
    off a (∑ i, y i) (∑ i, z i) (∑ i, y i) (∑ i, z i) := by
  simp only [off,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,← mul_sum]

lemma diagonal_sum (a : Fin n → ℝ) (y z : ι → ℝ) :
    off a (∑ i, y i) (∑ i, z i) (∑ i, y i) (∑ i, z i) +
      (∑ i, (diag a (y i) (z i) (y i) (z i) - off a (y i) (z i) (y i) (z i))) =
    square a (∑ i, y i) (∑ i, z i) (∑ i, y i^2) (∑ i, z i^2) (∑ i, y i*z i) := by
  have ht (i : ι) : z i*y i = y i*z i := mul_comm _ _
  simp only [diag,off,square,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,ht,
    ← sq]
  ring

lemma second (ha : ∑ i, a i = 0) (y z : ι → ℝ) :
    avg (fun σ => cost p a y z σ ^ 2) =
    square a (∑ i, y i) (∑ i, z i) (∑ i, y i^2) (∑ i, z i^2) (∑ i, y i*z i) := by
  classical
  have hm (i j : ι) :
      avg (fun σ => onPair a (p.u i) (p.v i) 0 (y i) (z i) σ *
        onPair a (p.u j) (p.v j) 0 (y j) (z j) σ) =
      off a (y i) (z i) (y j) (z j) + (if i=j then
        diag a (y i) (z i) (y i) (z i)-off a (y i) (z i) (y i) (z i) else 0) := by
    by_cases h : i=j
    · subst j
      rw [same ha (p.uv i i),ite_eq_left rfl]
      ring
    rw [ite_eq_right h,add_zero]
    exact separate ha (p.uv i i) (p.left.ne (Ne.symm h)) (p.uv j i)
      (p.uv i j).symm (p.right.ne (Ne.symm h)) (p.uv j j) _ _ _ _
  simp only [cost,sq,sum_mul,mul_sum,avg_sum,hm,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm,both_sum,diagonal_sum]
  simp only [sq]

end
end Halfspace.Two.Edge
