import Half.PairDraw

/-! # A quadratic on an ordered pair of distinct positions

The same bilinear form gives the square on a marked pair and its
correlation with the product on any disjoint edge. -/
namespace Halfspace.Two
open Finset Y.Matching
noncomputable section
variable {n : ℕ} {i j k l : Fin n} {a : Fin n → ℝ}

def pairs (n : ℝ) := n*(n-1)
def quad (x y z u v : ℝ) := x*(u^2+v^2) + y*(u*v) + z*(u+v)
def onPair (a : Fin n → ℝ) (i j : Fin n) (x y z : ℝ) (σ : Perm n) :=
  quad x y z (a (σ i)) (a (σ j))

def pairMean (n A x y : ℝ) := (2*(n-1)*x-y)*A

def pairCross (n A P Q x y z r s t : ℝ) :=
  x*r*(2*((n-2)*Q+A^2)) + y*s*(A^2-Q) + z*t*(2*(n-2)*A)
  - (x*s+y*r)*(2*Q) + (x*t+z*r)*(2*(n-2)*P) - (y*t+z*s)*(2*P)

private lemma single_draw (a : Fin n → ℝ) (i : Fin n) :
    pairs n * avg (fun σ => a (σ i)) = (n-1 : ℝ) * ∑ l, a l := by
  rw [G.avg_coord, G.μ, pairs]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  field_simp

lemma pair_mean (ha : ∑ i, a i = 0) (hij : i ≠ j) (x y z : ℝ) :
    pairs n * avg (onPair a i j x y z) = pairMean n (dot a a) x y := by
  unfold onPair quad
  simp only [avg_add,avg_mul]
  have h := draw_prod hij a a
  rw [ha, ← dot, dot_self_eq] at h
  rw [pairMean,dot_self_eq]
  unfold pairs at *
  have hu := single_draw (fun i => a i^2) i
  have hv := single_draw (fun i => a i^2) j
  have hw := single_draw a i
  have ht := single_draw a j
  rw [ha] at hw ht
  unfold pairs at *
  linarith only [congrArg (x * ·) hu, congrArg (x * ·) hv, congrArg (z * ·) hw,
    congrArg (z * ·) ht,congrArg (y * ·) h]

set_option maxHeartbeats 800000 in
lemma pair_cross (ha : ∑ i, a i = 0) (hij : i ≠ j) (x y z r s t : ℝ) :
    pairs n * avg (fun σ => onPair a i j x y z σ * onPair a i j r s t σ) =
      pairCross n (dot a a) (∑ i, a i^3) (∑ i, a i^4) x y z r s t := by
  have expand (u v : ℝ) :
      quad x y z u v * quad r s t u v =
        x*r*(u^4+v^4) + (2*x*r+y*s)*(u^2*v^2) +
        (x*s+y*r)*(u^3*v+v^3*u) +
        (x*t+z*r)*(u^3+v^3) + (x*t+z*r+y*t+z*s)*(u^2*v+v^2*u) +
        z*t*(u^2+v^2) + (2*z*t)*(u*v) := by unfold quad; ring
  simp only [onPair,expand,avg_add,avg_mul,pairCross,dot_self_eq,pairs]
  have h11 := draw_prod hij a a
  have h21 := draw_prod hij (fun i => a i^2) a
  have h12 := draw_prod hij.symm (fun i => a i^2) a
  have h31 := draw_prod hij (fun i => a i^3) a
  have h13 := draw_prod hij.symm (fun i => a i^3) a
  have h22 := draw_prod hij (fun i => a i^2) (fun i => a i^2)
  simp only [ha, show ∀ u : ℝ, u*u = u^2 from fun u => by ring,
    show ∀ u : ℝ, u^2*u = u^3 from fun u => by ring,
    show ∀ u : ℝ, u^3*u = u^4 from fun u => by ring,
    show ∀ u : ℝ, (u^2)^2 = u^4 from fun u => by ring] at h11 h21 h12 h31 h13 h22
  have h2 := single_draw (fun i => a i^2) i
  have g2 := single_draw (fun i => a i^2) j
  have h3 := single_draw (fun i => a i^3) i
  have g3 := single_draw (fun i => a i^3) j
  have h4 := single_draw (fun i => a i^4) i
  have g4 := single_draw (fun i => a i^4) j
  unfold pairs at h2 g2 h3 g3 h4 g4
  linarith only [congrArg (x*r * ·) h4,congrArg (x*r * ·) g4,
    congrArg ((2*x*r+y*s) * ·) h22,
    congrArg ((x*s+y*r) * ·) h31,congrArg ((x*s+y*r) * ·) h13,
    congrArg ((x*t+z*r) * ·) h3,congrArg ((x*t+z*r) * ·) g3,
    congrArg ((x*t+z*r+y*t+z*s) * ·) h21,congrArg ((x*t+z*r+y*t+z*s) * ·) h12,
    congrArg (z*t * ·) h2,congrArg (z*t * ·) g2,congrArg (2*z*t * ·) h11]

def disjointCross (n A P Q x y z : ℝ) :=
  -2 * (pairCross n A P Q x y z 2 2 0 - pairMean n A x y * A)

/-- The mixed moment with the matching correction on a disjoint edge. -/
lemma pair_disjoint (ha : ∑ i, a i = 0) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hkl : k ≠ l)
    (x y z : ℝ) :
    pairs n * ((n:ℝ)-2) * (n-3) *
        avg (fun σ => onPair a i j x y z σ * onPair a k l 0 (-2) 0 σ) =
      disjointCross n (dot a a) (∑ i, a i^3) (∑ i, a i^4) x y z := by
  let f := onPair a i j x y z
  have hf : Sees {i,j} f := by
    intro σ τ h
    simp only [f,onPair,h i (by simp),h j (by simp)]
  have h := draw_two _ _ hf (j := k) (k := l) (by simp [hki,hkj]) (by simp [hli,hlj]) hkl a
  simp only [card_insert_of_notMem (show i ∉ ({j} : Finset _) by simp [hij]),
    card_singleton,sum_insert (show i ∉ ({j} : Finset _) by simp [hij]),sum_singleton,
    ha, ← dot_self_eq] at h
  norm_num only [Nat.cast_add,Nat.cast_one,zero_sub,show (1:ℝ)+1=2 by norm_num] at h
  have he (σ : Perm n) :
      f σ * ((-(a (σ i) + a (σ j)))^2 - (dot a a - (a (σ i)^2 + a (σ j)^2))) =
      f σ * onPair a i j 2 2 0 σ - f σ * dot a a := by
    unfold onPair quad; ring
  have hg (σ : Perm n) : f σ * onPair a k l 0 (-2) 0 σ =
      -2 * (f σ * (a (σ k)*a (σ l))) := by unfold onPair quad; ring
  simp only [he,avg_sub,avg_mul'] at h
  change _ * avg (fun σ => f σ * onPair a k l 0 (-2) 0 σ) = _
  simp only [hg,avg_mul,disjointCross]
  have hm := pair_mean ha hij x y z
  have hc := pair_cross ha hij x y z 2 2 0
  unfold f at *
  linarith only [congrArg (pairs n * ·) h,congrArg (· * dot a a) hm,hc]

/-- Sum over any number of positions, separating diagonal and disjoint terms. -/
lemma avg_square_sum {r : ℕ} (g : Fin r → Perm n → ℝ) (d e f : ℝ)
    (hd : ∀ i, d * avg (fun σ => g i σ * g i σ) = e)
    (ho : ∀ i j, i ≠ j → d * avg (fun σ => g i σ * g j σ) = f) :
    d * avg (fun σ => (∑ i, g i σ)^2) = r * e + r * ((r:ℝ)-1) * f := by
  have h (i j : Fin r) :
      d * avg (fun σ => g i σ * g j σ) = f + (if i = j then e-f else 0) := by
    by_cases he : i = j
    · subst j; simp [hd]
    simp [he,ho i j he]
  simp only [sq,sum_mul,mul_sum,avg_sum,h,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring

end
end Halfspace.Two
