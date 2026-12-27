import Half.PairEnergy

/-! # The first two moments of a matching with one marked pair

The coefficients x,y,z on the marked pair are arbitrary. The matching
need not cover all positions. -/
namespace Halfspace.Two
open Finset Y.Matching
noncomputable section

structure Marked (n r : ℕ) where
  i : Fin n
  j : Fin n
  u : Fin r → Fin n
  v : Fin r → Fin n
  ij : i ≠ j
  ui : ∀ k, u k ≠ i
  uj : ∀ k, u k ≠ j
  vi : ∀ k, v k ≠ i
  vj : ∀ k, v k ≠ j
  uv : ∀ k l, u k ≠ v l
  left : Function.Injective u
  right : Function.Injective v

namespace Marked
variable {n r : ℕ} (p : Marked n r) {a : Fin n → ℝ}

def part (a : Fin n → ℝ) (k : Fin r) := onPair a (p.u k) (p.v k) 0 (-2) 0
def mark (a : Fin n → ℝ) (x y z : ℝ) := onPair a p.i p.j x y z
def cost (a : Fin n → ℝ) (x y z : ℝ) (σ : Perm n) :=
  p.mark a x y z σ + ∑ k, p.part a k σ

lemma first (ha : ∑ i, a i = 0) (x y z : ℝ) :
    pairs n * avg (p.cost a x y z) =
      pairMean n (dot a a) x y + r * pairMean n (dot a a) 0 (-2) := by
  have h (k : Fin r) : pairs n * avg (p.part a k) = pairMean n (dot a a) 0 (-2) :=
    pair_mean ha (p.uv k k) _ _ _
  unfold cost mark
  rw [avg_add,avg_sum,mul_add,mul_sum,pair_mean ha p.ij]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def four (n : ℝ) := pairs n * (n-2) * (n-3)

lemma second (ha : ∑ i, a i = 0) (x y z : ℝ) :
    let A := dot a a
    let P := ∑ i, a i^3
    let Q := ∑ i, a i^4
    four n * avg (fun σ => p.cost a x y z σ ^ 2) =
      ((n:ℝ)-2)*(n-3) * pairCross n A P Q x y z x y z +
      2*r * disjointCross n A P Q x y z +
      (r * (((n:ℝ)-2)*(n-3) * pairCross n A P Q 0 (-2) 0 0 (-2) 0) +
        r * ((r:ℝ)-1) * disjointCross n A P Q 0 (-2) 0) := by
  intro A P Q
  have diag (i j : Fin n) (hij : i ≠ j) (b c d : ℝ) :
      four n * avg (fun σ => onPair a i j b c d σ * onPair a i j b c d σ) =
      ((n:ℝ)-2)*(n-3) * pairCross n A P Q b c d b c d := by
    rw [← pair_cross ha hij, four]
    ring
  have hs := avg_square_sum (p.part a) (four n)
    (((n:ℝ)-2)*(n-3) * pairCross n A P Q 0 (-2) 0 0 (-2) 0)
    (disjointCross n A P Q 0 (-2) 0)
    (fun k => diag _ _ (p.uv k k) _ _ _)
    (fun k l h => pair_disjoint ha (p.uv k k) (p.left.ne h.symm)
      (p.uv l k) (p.uv k l).symm (p.right.ne h.symm) (p.uv l l) _ _ _)
  have hc (k : Fin r) :
      four n * avg (fun σ => p.mark a x y z σ * p.part a k σ) =
      disjointCross n A P Q x y z :=
    pair_disjoint ha p.ij (p.ui k) (p.uj k) (p.vi k) (p.vj k) (p.uv k k) _ _ _
  have hm : four n * avg (fun σ => p.mark a x y z σ ^ 2) =
      ((n:ℝ)-2)*(n-3) * pairCross n A P Q x y z x y z := by
    simp only [sq]
    exact diag _ _ p.ij _ _ _
  have he (σ : Perm n) : p.cost a x y z σ ^ 2 = p.mark a x y z σ ^ 2 +
      2 * (∑ k, p.mark a x y z σ * p.part a k σ) + (∑ k, p.part a k σ)^2 := by
    rw [cost,add_sq,← mul_sum,mul_assoc]
  simp only [he,avg_add,avg_mul,avg_sum,mul_add,hm,hs]
  rw [mul_left_comm (four n) 2, mul_sum]
  simp only [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Marked

namespace Lone

def denom (m : ℝ) := m*(m-1)*(m-3)
def e (m q : ℝ) := (2*q*(m-2)-m)*(m-3)
def a0 (m q : ℝ) := 2*m^2+(6*q^2-9)*m+6-12*q-18*q^2
def gamma (m q : ℝ) := (4*q-2*q^2)*m^2+(22*q^2-20*q-2)*m-48*q^2
def j (m q : ℝ) := 8*q*((q-1)*m^2+(3-7*q)*m+12*q)
def k (m q : ℝ) := 8*q^2*(m-2)*(m-3)

variable {n r : ℕ} (p : Marked n r) {a : Fin n → ℝ}
def changeE (a : Fin n → ℝ) (q c : ℝ) := p.cost a (q-1) (2*q) (2*q*c)

lemma moments (ha : ∑ i, a i = 0) (hn : 2 < n) (hr : n = r+r+2) (q c : ℝ) :
    let A := dot a a
    let P := ∑ i, a i^3
    let Q := ∑ i, a i^4
    denom n * avg (changeE p a q c) = e n q * A ∧
    denom n * avg (fun σ => changeE p a q c σ ^ 2) =
      a0 n q * A^2 - gamma n q * Q + j n q*c*P + k n q*c^2*A := by
  intro A P Q
  have hr' : (r:ℝ) = ((n:ℝ)-2)/2 := by
    rw [hr]; push_cast; ring
  constructor
  · have h := p.first ha (q-1) (2*q) (2*q*c)
    rw [hr'] at h
    unfold pairMean pairs at h
    unfold denom changeE e A
    linarith only [congrArg (· * ((n:ℝ)-3)) h]
  · have h := p.second ha (q-1) (2*q) (2*q*c)
    dsimp only at h
    rw [hr'] at h
    have hn' : (2:ℝ) < n := by exact_mod_cast hn
    apply mul_left_cancel₀ (sub_pos.mpr hn').ne'
    unfold Marked.four disjointCross pairMean pairCross pairs at h
    unfold denom changeE a0 gamma j k A P Q
    linarith only [h]

end Lone
end
end Halfspace.Two
