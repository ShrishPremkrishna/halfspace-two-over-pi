import Half.Permutations
import Half.YaPerm

/-! # A random perfect matching by conjugating reversal -/

namespace Halfspace.Y.Matching
open Finset
noncomputable section

variable {n : ℕ}

def mate (σ : Perm n) (i : Fin n) : Fin n := σ.symm (σ i).rev

def edge (i j : Fin n) (σ : Perm n) : ℝ := if (σ i).rev = σ j then 1 else 0

lemma rev_ne (he : Even n) (i : Fin n) : i.rev ≠ i := by
  obtain ⟨k,hk⟩ := he
  intro h
  have hh := congrArg Fin.val h
  simp only [Fin.rev] at hh
  omega

lemma edge_mate (i j : Fin n) (σ : Perm n) :
    edge i j σ = if mate σ i = j then 1 else 0 := by
  simp [edge,mate,Equiv.symm_apply_eq]

lemma edge_self (he : Even n) (i : Fin n) (σ : Perm n) : edge i i σ = 0 := by
  simp [edge,rev_ne he]

lemma edge_sum (i : Fin n) (σ : Perm n) : ∑ j, edge i j σ = 1 := by
  simp [edge_mate]

lemma edge_perm (p : Perm n) (i j : Fin n) (σ : Perm n) :
    edge i j (p.trans σ) = edge (p i) (p j) σ := rfl

lemma edge_nonneg (i j : Fin n) (σ : Perm n) : 0 ≤ edge i j σ := by
  unfold edge; split <;> norm_num

lemma edge_mean (hn : 12 ≤ n) (he : Even n) (i j : Fin n) (hij : i ≠ j) :
    avg (edge i j) = 1/((n:ℝ)-1) := by
  have h (k : Fin n) : avg (edge i k) = avg (edge i j) -
      (if k = i then avg (edge i j) else 0) := by
    by_cases hk : k = i
    · subst k; rw [show edge i i = fun _ => 0 from funext (edge_self he i), avg_const]; simp
    rw [ite_eq_right hk, sub_zero, ← avg_perm (Equiv.swap j k) (edge i j)]
    simp only [edge_perm, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hk)]
  have hh := avg_congr (fun σ => edge_sum i σ)
  rw [avg_sum, avg_const] at hh
  rw [sum_congr rfl (fun k _ => h k)] at hh
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true] at hh
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  rw [eq_div_iff (by linarith : (n:ℝ)-1 ≠ 0)]
  linarith

/-- Condition on one edge. A third vertex is paired uniformly with one of
the n-3 remaining vertices. -/
lemma joint (hn : 12 ≤ n) (he : Even n) (i j k l : Fin n)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    avg (fun σ => edge i j σ * edge k l σ) ≤ avg (edge i j) / ((n:ℝ)-3) := by
  let P (u : Fin n) := avg (fun σ => edge i j σ * edge k u σ)
  have h₀ : 0 ≤ avg (edge i j) := by
    rw [← avg_const (n := n) 0]; exact avg_mono (edge_nonneg i j)
  have hzero (u : Fin n) (hu : u = i ∨ u = j ∨ u = k) : P u = 0 := by
    have hh (σ : Perm n) : edge i j σ * edge k u σ = 0 := by
      rcases hu with rfl|rfl|rfl
      · unfold edge
        split <;> rename_i h
        · rw [ite_eq_right (by
            intro h'
            have : σ k = σ j := by rw [← h, ← h', Fin.rev_rev]
            exact hkj (σ.injective this)), mul_zero]
        rw [zero_mul]
      · unfold edge
        split <;> rename_i h
        · rw [ite_eq_right (by
            intro h'
            have : (σ k).rev = (σ i).rev := h'.trans h.symm
            exact hki (σ.injective (Fin.revPerm.injective this))), mul_zero]
        rw [zero_mul]
      rw [edge_self he, mul_zero]
    exact (avg_congr hh).trans (avg_const _)
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-3 := by linarith
  by_cases hl : l = i ∨ l = j ∨ l = k
  · exact (hzero l hl).le.trans (div_nonneg h₀ hd.le)
  push Not at hl
  have hh (u : Fin n) : P u = P l - (if u=i then P l else 0) -
      (if u=j then P l else 0) - (if u=k then P l else 0) := by
    by_cases hu : u = i ∨ u = j ∨ u = k
    · rw [hzero u hu]
      rcases hu with rfl|rfl|rfl <;> simp [hij,hij.symm,hki,hki.symm,hkj,hkj.symm]
    push Not at hu
    rw [ite_eq_right hu.1, ite_eq_right hu.2.1, ite_eq_right hu.2.2, sub_zero, sub_zero, sub_zero]
    unfold P
    rw [← avg_perm (Equiv.swap l u) (fun σ => edge i j σ * edge k l σ)]
    simp only [edge_perm, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hl.1.symm hu.1.symm,
      Equiv.swap_apply_of_ne_of_ne hl.2.1.symm hu.2.1.symm,
      Equiv.swap_apply_of_ne_of_ne hl.2.2.symm hu.2.2.symm]
  have hsum : ∑ u, P u = avg (edge i j) := by
    unfold P
    rw [← avg_sum]
    simp only [← mul_sum, edge_sum, mul_one]
  rw [sum_congr rfl (fun u _ => hh u)] at hsum
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true] at hsum
  change P l ≤ _
  rw [le_div_iff₀ hd]
  linarith

end
end Halfspace.Y.Matching
