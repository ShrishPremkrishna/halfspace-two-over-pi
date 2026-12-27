import Half.YbPairs

/-! # Extract the signed pair from an integer vector of square two -/

namespace Halfspace.Y
open Real Finset
noncomputable section

lemma extract_two {ι : Type} [Fintype ι] (l : ι → ℤ) (h : ∑ i, (l i:ℝ)^2 = 2) :
    ∃ (i j : ι) (s t : ℝ), i ≠ j ∧ (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      ∀ f : ι → ℝ, ∑ u, f u * (l u:ℝ) = f i * s + f j * t := by
  classical
  let A := univ.filter fun i => l i ≠ 0
  have hv (i : ι) (hi : i ∈ A) : (l i : ℝ) = 1 ∨ (l i : ℝ) = -1 := by
    have he : (l i:ℝ)^2 ≤ 2 := (single_le_sum (s := univ) (f := fun u => (l u:ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans h.le
    have h' : -2 < (l i:ℝ) ∧ (l i:ℝ) < 2 := by constructor <;> nlinarith
    have hh : -2 < l i ∧ l i < 2 := by exact_mod_cast h'
    have hz := (mem_filter.mp hi).2
    exact_mod_cast (show l i = 1 ∨ l i = -1 by omega)
  have hz (i : ι) (hi : i ∉ A) : (l i:ℝ) = 0 := by simpa [A] using hi
  have ha : A.card = 2 := by
    have hh : (A.card:ℝ) = 2 := by
      rw [← h, ← sum_subset (subset_univ A) (fun i _ hi => by rw [hz i hi]; norm_num)]
      have hone (i : ι) (hi : i ∈ A) : (l i:ℝ)^2 = 1 := by rcases hv i hi with h|h <;> rw [h] <;> norm_num
      rw [sum_congr rfl hone, sum_const, nsmul_eq_mul,mul_one]
    exact_mod_cast hh
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp ha
  refine ⟨i,j,l i,l j,hij,hv i (by simp [he]),hv j (by simp [he]),fun f => ?_⟩
  rw [← sum_subset (subset_univ A) (fun i _ hi => by rw [hz i hi,mul_zero]),he]
  simp [hij]

variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

def centered (x : Fin n → ℝ) := fun i => x i - (∑ j, x j)/n

lemma centered_norm (hn : 0 < n) (x : Fin n → ℝ) :
    dot (centered x) (centered x) = dot x x - (∑ i, x i)^2/n := by
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn
  simp only [dot_self_eq, centered, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

lemma centered_dot (ha : ∑ i, a i = 0) (x : Fin n → ℝ) :
    dot a (centered x) = dot a x := by simp [dot, centered, mul_sub, sum_sub_distrib, ← sum_mul, ha]

lemma close_proj (hn : 0 < n) (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1)
    (x : Fin n → ℝ) (y : Fin q → ℝ) (h2 : dot x x + dot y y = 2)
    (r : ℝ) (hr : dot (a-r • centered x) (a-r • centered x) + dot (b-r • y) (b-r • y) ≤ 2.4*0.031) :
    0.962*√(2-(∑ i, x i)^2/n) ≤ |dot a x + dot b y| := by
  let L := 2-(∑ i, x i)^2/n
  let A := dot a x + dot b y
  have hl : 0 ≤ L := by
    unfold L; linarith [centered_norm hn x, dot_self_nonneg (centered x), dot_self_nonneg y]
  simp only [dot_sub_self,dot_smul_right,dot_smul_left,centered_dot ha,centered_norm hn] at hr
  have hh : 0.962^2 ≤ 2*r*A-r^2*L := by
    unfold L A
    linarith [congrArg (fun t => r^2*t) h2]
  change 0.962*√L ≤ |A|
  apply (abs_le_of_sq_le_sq' _ (abs_nonneg _)).2
  rw [sq_abs,mul_pow,sq_sqrt hl]
  linarith [mul_le_mul_of_nonneg_right hh hl, sq_nonneg (r*L-A)]

end
end Halfspace.Y
