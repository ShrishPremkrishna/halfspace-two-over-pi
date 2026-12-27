import Half.TestExcess

/-! # Uniform bounds on one cancellation from the original pair price -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p q H : ℝ} {v : Fin n → ℝ}

namespace PairData
variable (s : PairData v)

lemma new_i (k : Fin n → ℤ) :
    |vec (s.merge k) s.i| ≤ |vec k s.i|+|vec k s.j| := by
  rcases s.left with ha|ha <;> rcases s.right with hb|hb <;>
    simp [merge,vec,s.ne,ha,hb] <;> first | exact abs_add_le _ _ | exact abs_sub _ _

lemma merge_sum (k : Fin n → ℤ) (f : ℝ → ℝ) (h : f 0 = 0) :
    ∑ i, f (vec (s.merge k) i) = (∑ i, f (vec k i)) - f (vec k s.i) -
      f (vec k s.j) + f (vec (s.merge k) s.i) := by
  have he (i : Fin n) : f (vec (s.merge k) i) = f (vec k i) -
      (if i = s.i then f (vec k s.i) else 0) - (if i = s.j then f (vec k s.j) else 0) +
      (if i = s.i then f (vec (s.merge k) s.i) else 0) := by
    by_cases hi : i = s.i
    · subst i; simp [s.ne]
    by_cases hj : i = s.j
    · subst i; rw [vec_merge,at_j,h]; simp [hi]
    simp [vec,merge,hi,hj]
  rw [sum_congr rfl fun i _ => he i]
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

lemma merge_ones (k : Fin n → ℤ) :
    ((ones k).card:ℝ)-2 ≤ ((ones (s.merge k)).card:ℝ) := by
  let f := fun x : ℝ => if |x| = 1 then (1:ℝ) else 0
  have he (l : Fin n → ℤ) : ∑ i, f (vec l i) = ((ones l).card:ℝ) := by
    have hf (i : Fin n) : |vec l i| = 1 ↔ (l i).natAbs = 1 := by
      rw [show |vec l i| = ((l i).natAbs:ℝ) by simp [vec]]
      exact_mod_cast Iff.rfl
    simp only [f,hf,← sum_filter,sum_const,nsmul_eq_mul,mul_one,ones]
  rw [← he,← he,s.merge_sum k f (by norm_num [f])]
  unfold f
  split_ifs <;> linarith

lemma merge_size (h : Budget k 2 p q) (i : Fin n) : |vec (s.merge k) i| ≤ 2*p := by
  by_cases hi : i = s.i
  · subst i; exact (s.new_i k).trans (h.two s.ne)
  by_cases hj : i = s.j
  · subst i; rw [vec_merge,at_j,abs_zero]; linarith only [h.pos]
  rw [show vec (s.merge k) i = vec k i by simp [vec,merge,hi,hj]]
  exact (le_add_of_nonneg_right (abs_nonneg (vec k s.i))).trans (h.two hi)

lemma merge_mass (h : Budget k 2 p q) :
    mass k-2*p^2 ≤ mass (s.merge k) ∧ mass (s.merge k) ≤ mass k+2*p^2 := by
  have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (h.two s.ne) 2
  have he : |vec k s.i * vec k s.j| ≤ p^2 := by
    rw [abs_mul]
    linarith only [hh,sq_nonneg (|vec k s.i|-|vec k s.j|)]
  have ⟨hl,hu⟩ := abs_le.mp he
  rw [mass,dot_self_eq,mass,dot_self_eq,s.merge_sum k (fun x => x^2) (by norm_num)]
  rcases s.left with ha|ha <;> rcases s.right with hb|hb <;>
    simp only [vec,merge,ite_eq_right s.ne,ha,hb,add_zero] at * <;>
    push_cast <;> constructor <;> linarith only [hl,hu]

lemma merge_fourth (h : Budget k 2 p q) :
    ∑ i, vec (s.merge k) i ^ 4 ≤ (∑ i, vec k i ^ 4) + (2*p)^4 := by
  rw [s.merge_sum k (fun x => x^4) (by norm_num)]
  have he := pow_le_pow_left₀ (abs_nonneg _) (s.merge_size h s.i) 4
  rw [Even.pow_abs (by decide : Even (4:ℕ))] at he
  linarith only [he,show 0 ≤ vec k s.i ^ 4 by positivity,show 0 ≤ vec k s.j ^ 4 by positivity]

lemma merge_price (h : Budget k 2 p q) (hd : 0 < mass (s.merge k))
    (hh : 3*p ≤ H*√(mass (s.merge k))) : PriceCap (unitBlock (s.merge k)) 2 H := by
  have hq : 0 ≤ q := by linarith only [h.pos,h.lower]
  refine raw_price hd hq (by norm_num) (fun i => (s.merge_size h i).trans
    (by linarith only [h.pos,h.lower])) ?_
  rw [s.merge_sum k (threshCost q) (by simp [threshCost,hq])]
  have ht : threshCost q (vec (s.merge k) s.i) ≤
      threshCost q (vec k s.i)+threshCost q (vec k s.j)+q := by
    unfold threshCost
    apply max_le
    · exact add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) hq
    linarith only [s.new_i k,le_max_right (0:ℝ) (|vec k s.i|-q),le_max_right (0:ℝ) (|vec k s.j|-q)]
  linarith only [h.total,ht,h.upper,hh]

end PairData
end
end Halfspace.Two.Test
