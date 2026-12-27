import Half.YcBounds

/-! # At most one free coefficient rounds away from zero -/

namespace Halfspace.Y
open Real Finset

variable {n q M A H R : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ} {e L d : ℝ}

lemma zero_le_D (a : Fin n → ℝ) (t : ℝ) : 0 ≤ D a t := sqrt_nonneg _

lemma phase_upper (a : Fin n → ℝ) (b : Fin q → ℝ) (t : ℝ) :
    E (fun x y => cos (t * form a b x y)) ≤ exp (-(D b t)^2 / 2) := by
  rw [E_sm, ← sm_const (n := n) (exp _)]
  apply sm_mono
  intro x
  have h (y : Cube q) : t * form a b x y = lin (t • b) y + t * lin a x.val := by
    rw [form, lin_smul, mul_add, add_comm]
  simp only [h, Ex_cos, Pi.smul_apply, smul_eq_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (abs_prod_cos_le _ _)

lemma SmallCase.radii (c : SmallCase n M A H R e L) :
    0 < L ∧ L ≤ 0.2499 ∧ 0 < 1-21.8*e ∧
    2*(1+2/((n:ℝ)-2))*L^2 ≤ (R/1000 : ℝ)^2 ∧
    1 < (1-21.8*e) * ∑ i ∈ range 9, (2*(3.14159*L)^2)^i / i.factorial := by
  cases c <;> norm_num [sum_range_succ, Nat.factorial]

lemma SmallCase.distance (c : SmallCase n M A H R e L)
    (hd : 1 - 21.8*e ≤ exp (-(D b (2*π/d))^2 / 2)) :
    D b (2*π/d) < 2*π*L := by
  obtain ⟨hl, _, he, _, h⟩ := c.radii
  have he' := mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg
    (show 0 ≤ 2*(3.14159*L)^2 by positivity) 9) he.le
  by_contra! hD
  have hπ : 2*(3.14159*L) ≤ D b (2*π/d) := by
    rw [← mul_assoc]; apply le_trans _ hD; gcongr; linarith [pi_gt_d6]
  have hh := pow_le_pow_left₀ (by positivity) hπ 2
  have h' := (h.trans_le he').trans_le (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
  rw [← exp_add, one_lt_exp_iff] at h'
  linarith only [hh,h']

lemma scale_limits (hn : 4 ≤ n) (hv : dot a a + dot b b = 1) :
    √2 ≤ scale n (dot a a) ∧ scale n (dot a a)^2 ≤ 2*(1+2/((n:ℝ)-2)) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)-2 := by linarith
  have hu := dot_self_nonneg a
  constructor
  · unfold scale
    apply sqrt_le_sqrt
    linarith [div_nonneg (show 0 ≤ 2*dot a a by positivity) ht.le]
  rw [scale_sq hn hu]
  gcongr
  linarith [dot_self_nonneg b]

/-- Undo the dilation in the distance to the cosine lattice. -/
lemma lattice_error (hd : 0 < d) (hl : 0 < L) (hD : D b (2*π/d) < 2*π*L) :
    ∃ l : Fin q → ℤ, ∑ i, (b i - d * l i/2)^2 < d^2 * L^2 := by
  let l (i : Fin q) := round ((2*π/d*b i)/π)
  refine ⟨l, ?_⟩
  have he (i : Fin q) : dpi (2*π/d*b i)^2 = (2*π/d)^2 * (b i-d*l i/2)^2 := by
    rw [dpi, sq_abs, ← mul_pow]
    congr 1
    unfold l
    field_simp
  have h := pow_lt_pow_left₀ hD (zero_le_D _ _) (by decide : 2 ≠ 0)
  rw [D_sq_eq] at h
  simp only [he, ← mul_sum] at h
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (2*π/d))
  refine h.trans_eq ?_
  field_simp

lemma at_most_one {l : Fin q → ℤ} (hd : √2 ≤ d) (hl : 0 < L) (hl' : L ≤ 0.2499)
    (hp : ∀ i j, i ≠ j → |b i| + |b j| < 0.911)
    (hh : ∑ i, (b i - d * l i/2)^2 < d^2 * L^2)
    (i j : Fin q) (hi : l i ≠ 0) (hj : l j ≠ 0) : i = j := by
  have hd' := (by positivity : 0 < √2).trans_le hd
  let u (k : Fin q) := b k - d*l k/2
  have hu (k : Fin q) (hk : l k ≠ 0) : d/2 ≤ |b k| + |u k| := by
    have h₁ : (1 : ℝ) ≤ |(l k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h₂ := abs_sub (b k) (u k)
    rw [show b k - u k = d*l k/2 by unfold u; ring, abs_div, abs_mul, abs_of_pos hd',
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₂
    nlinarith
  by_contra hij
  have h₂ : u i ^ 2 + u j ^ 2 < d^2*L^2 := by
    rw [← sum_pair (f := fun k => u k ^ 2) hij]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans_lt hh
  have h₃ : |u i| + |u j| ≤ √2*d*L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (|u i|-|u j|), sq_abs (u i), sq_abs (u j)]
  have hs : 1.4142 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have hs' : √2 ≤ 1.415 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h₄ : 0 ≤ 1-√2*L := by nlinarith
  have h₅ := mul_le_mul_of_nonneg_right hd h₄
  rw [mul_sub, mul_one, ← mul_assoc, mul_self_sqrt (by norm_num)] at h₅
  linarith only [hu i hi, hu j hj, hp i j hij, h₃, h₅, hs, hl']

end Halfspace.Y
