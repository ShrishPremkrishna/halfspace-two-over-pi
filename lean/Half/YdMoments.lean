import Half.YdEdges

/-! # First and second moments of a nonnegative matching cost -/

namespace Halfspace.Y.Matching
open Finset
noncomputable section

variable {n : ℕ} (h : Fin n → Fin n → ℝ)

def cost (σ : Perm n) := (∑ i, ∑ j, edge i j σ * h i j) / 2

lemma cost_eq (σ : Perm n) : cost h σ = (∑ i, h i (mate σ i)) / 2 := by
  simp [cost, edge_mate, ite_mul]

lemma cost_nn (h0 : ∀ i j, 0 ≤ h i j) (σ : Perm n) : 0 ≤ cost h σ := by
  rw [cost_eq]
  exact div_nonneg (sum_nonneg fun _ _ => h0 _ _) (by norm_num)

lemma avg_cost (hn : 12 ≤ n) (he : Even n) (hd : ∀ i, h i i = 0) :
    avg (cost h) = (∑ i, ∑ j, h i j) / (2*((n:ℝ)-1)) := by
  have heq (i j : Fin n) : avg (edge i j) * h i j = h i j / ((n:ℝ)-1) := by
    by_cases hij : i = j
    · subst j; simp [hd]
    rw [edge_mean hn he _ _ hij]; ring
  unfold cost
  simp only [avg_div, avg_sum, avg_mul', heq, ← sum_div]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

lemma avg_edge_cost (hn : 12 ≤ n) (he : Even n) (h0 : ∀ i j, 0 ≤ h i j)
    (h1 : ∀ i j, h i j ≤ 1) (i j : Fin n) :
    avg (fun σ => edge i j σ * cost h σ) ≤
    avg (edge i j) * (1 + (∑ k, ∑ l, h k l) / (2*((n:ℝ)-3))) := by
  by_cases hij : i = j
  · subst j
    simp only [show edge i i = fun _ => 0 from funext (edge_self he i), zero_mul, avg_const]
    exact le_rfl
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have h₃ : 0 < (n:ℝ)-3 := by linarith
  let p := avg (edge i j)
  have hp : 0 ≤ p := by unfold p; rw [edge_mean hn he _ _ hij]; exact one_div_nonneg.mpr (by linarith)
  have estimate (k : Fin n) :
      avg (fun σ => edge i j σ * (∑ l, edge k l σ * h k l)) ≤
      (if k=i then p else 0) + (if k=j then p else 0) +
        p/((n:ℝ)-3) * ∑ l, h k l := by
    have ht : 0 ≤ p/((n:ℝ)-3) * ∑ l, h k l :=
      mul_nonneg (div_nonneg hp h₃.le) (sum_nonneg fun _ _ => h0 _ _)
    by_cases hk : k = i ∨ k = j
    · have hh : avg (fun σ => edge i j σ * (∑ l, edge k l σ * h k l)) ≤ p := by
        apply avg_mono
        intro σ
        exact mul_le_of_le_one_right (edge_nonneg _ _ _)
          ((sum_le_sum fun l _ => mul_le_of_le_one_right (edge_nonneg k l σ) (h1 k l)).trans
          (edge_sum k σ).le)
      apply hh.trans
      rcases hk with rfl|rfl <;> simp [hij,Ne.symm hij,ht]
    push Not at hk
    simp only [hk.1, hk.2, ite_false, add_zero, zero_add, mul_sum, ← mul_assoc, avg_sum, avg_mul']
    exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
      (joint hn he i j k l hij hk.1 hk.2) (h0 _ _)
  unfold cost
  have expn (σ : Perm n) : edge i j σ * ((∑ k, ∑ l, edge k l σ * h k l) / 2) =
      (∑ k, edge i j σ * (∑ l, edge k l σ * h k l)) / 2 := by rw [← mul_div_assoc, mul_sum]
  simp only [expn, avg_div, avg_sum]
  have hh := sum_le_sum (s := univ) (fun k _ => estimate k)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum] at hh
  refine le_trans (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)) ?_
  unfold p
  exact le_of_eq (by field_simp; ring)

lemma second_cost (hn : 12 ≤ n) (he : Even n) (hd : ∀ i, h i i = 0)
    (h0 : ∀ i j, 0 ≤ h i j) (h1 : ∀ i j, h i j ≤ 1) :
    avg (fun σ => cost h σ ^ 2) ≤ avg (cost h) + 11/9 * avg (cost h)^2 := by
  let T := ∑ i, ∑ j, h i j
  let K := 1 + T / (2*((n:ℝ)-3))
  have hexp (F : Perm n → ℝ) : avg (fun σ => cost h σ * F σ) =
      (∑ i, ∑ j, avg (fun σ => edge i j σ * F σ) * h i j) / 2 := by
    simp only [cost, div_mul_eq_mul_div, sum_mul, mul_right_comm (edge _ _ _) (h _ _) (F _),
      avg_div, avg_sum, avg_mul']
  have hh : avg (fun σ => cost h σ * cost h σ) ≤ avg (fun σ => cost h σ * K) := by
    rw [hexp,hexp]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (by norm_num)
    rw [avg_mul']
    exact mul_le_mul_of_nonneg_right (avg_edge_cost h hn he h0 h1 i j) (h0 _ _)
  rw [avg_mul'] at hh
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have h₃ : 0 < (n:ℝ)-3 := by linarith
  have hK : K = 1 + ((n:ℝ)-1)/(n-3)*avg (cost h) := by
    rw [avg_cost h hn he hd]; unfold K T; field_simp
  have hr : ((n:ℝ)-1)/(n-3) ≤ 11/9 := by rw [div_le_iff₀ h₃]; linarith
  rw [hK] at hh
  simp only [sq]
  linarith only [hh, mul_le_mul_of_nonneg_right hr (sq_nonneg (avg (cost h)))]

lemma second_shift (hn : 12 ≤ n) (he : Even n) (hd : ∀ i, h i i = 0)
    (h0 : ∀ i j, 0 ≤ h i j) (h1 : ∀ i j, h i j ≤ 1) {C : ℝ} (hc : 0 ≤ C) :
    let Z := fun σ => C + cost h σ
    avg (fun σ => Z σ ^ 2) ≤ avg Z + 11/9 * avg Z ^ 2 := by
  have hn' : 0 ≤ avg (cost h) := (avg_const (n := n) 0).symm.le.trans (avg_mono (cost_nn h h0))
  dsimp only
  simp only [add_sq, avg_add, avg_const, avg_mul]
  nlinarith [second_cost h hn he hd h0 h1]

end
end Halfspace.Y.Matching
