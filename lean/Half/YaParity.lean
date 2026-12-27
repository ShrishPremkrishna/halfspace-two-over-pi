import Half.YcBounds
import Half.YbFourth

/-! # The parity and refined second moment of the rounding error -/

namespace Halfspace.Y
open Finset Real
noncomputable section

/-- Error after rounding to an integer. -/
def err (x : ℝ) : ℝ := x - round x

lemma err_upper (x : ℝ) : err x ^ 2 ≤ 2 * |x| * (|x| - 1) ^ 2 := by
  have h0 := abs_nonneg x
  rcases le_total |x| (1/2) with h | h
  · have h1 : |err x| ≤ |x| := by simpa [err] using round_le x 0
    rw [← sq_abs (err x)]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
    have h2 : |x| ≤ 2 * (|x| - 1) ^ 2 := by nlinarith [sq_nonneg (|x| - 1/2)]
    linarith [mul_le_mul_of_nonneg_left h2 h0]
  · have h1 : |err x| ≤ |abs x - 1| := by
      rcases abs_choice x with e | e
      · rw [e]; simpa [err] using round_le x 1
      · rw [e, show -x - 1 = -(x - (-1)) by ring, abs_neg]
        simpa [err] using round_le x (-1)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, sq_abs] at h2
    exact h2.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))

lemma err_lower (x : ℝ) (j : ℤ) :
    x ^ 2 - 27 / 16 * x ^ 4 ≤ (x - j) ^ 2 := by
  rcases eq_or_ne j 0 with rfl | hj
  · push_cast; linarith [show 0 ≤ x ^ 4 by positivity]
  have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hj2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hj1 2
    rwa [sq_abs, one_pow] at this
  have hpoly : 0 ≤ (3 * x - 2 * j) ^ 2 * (3 * x ^ 2 + 4 * x * j + 4 * (j : ℝ) ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (x + 2 * j), sq_nonneg x])
  apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) ^ 2 by linarith)
  linarith [mul_le_mul_of_nonneg_left hj2 (show 0 ≤ x ^ 4 by positivity)]

variable {n q : ℕ} {a u : Fin n → ℝ} {b v : Fin q → ℝ} {l : Fin n → ℤ} {k : Fin q → ℤ}

def liftZ (l : Fin n → ℤ) : Fin n → ℝ := fun i => l i
def centerZ (l : Fin n → ℤ) : Fin n → ℝ := fun i => (l i : ℝ) - (∑ j, (l j : ℝ)) / n

lemma centerZ_sum (l : Fin n → ℤ) : ∑ i, centerZ l i = 0 := by
  by_cases hn : n = 0
  · subst n; simp
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [centerZ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ h0, sub_self]

lemma centerZ_lin (he : Even n) (l : Fin n → ℤ) (x : Slice n) :
    lin (centerZ l) x.val = lin (liftZ l) x.val := by
  simp only [lin, centerZ, liftZ, sub_mul, sum_sub_distrib, ← mul_sum, slice_sum he, mul_zero, sub_zero]

/-- The residual of the rounded direction. -/
structure Residue (a : Fin n → ℝ) (b : Fin q → ℝ) (d : ℝ) (l : Fin n → ℤ) (k : Fin q → ℤ)
    (u : Fin n → ℝ) (v : Fin q → ℝ) : Prop where
  left : u = d⁻¹ • a - (1/2:ℝ) • centerZ l
  right : v = d⁻¹ • b - (1/2:ℝ) • liftZ k
  small : dot u u + dot v v < 1 / 16

variable {d : ℝ}

lemma Residue.sum_zero (h : Residue a b d l k u v) (ha : ∑ i, a i = 0) : ∑ i, u i = 0 := by
  rw [h.left]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
    centerZ_sum, ha, mul_zero, sub_zero]

lemma Residue.level (h : Residue a b d l k u v) (he : Even n) (x : Slice n) (y : Cube q) :
    ∃ j : ℤ, form a b x y / d - form u v x y = (((∑ i, l i) + ∑ i, k i : ℤ) : ℝ) / 2 + j := by
  obtain ⟨i, hi⟩ := lin_int l x.val
  obtain ⟨j, hj⟩ := lin_int k y
  refine ⟨i + j, ?_⟩
  rw [form, form, h.left, h.right, lin_sub, lin_sub, lin_smul, lin_smul, lin_smul, lin_smul,
    centerZ_lin he]
  unfold liftZ
  rw [hi, hj, Int.cast_add, Int.cast_add]
  ring

lemma second_range (hn : 12 ≤ n) (he : Even n) (hu : ∑ i, u i = 0)
    (hs : dot u u + dot v v < 1 / 16) :
    dot u u + dot v v ≤ E (fun x y => form u v x y ^ 2) ∧
      E (fun x y => form u v x y ^ 2) < 3 / 44 := by
  rw [form_second he hu]
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) - 1 := by linarith
  have h1 : dot u u ≤ n * dot u u / (n - 1 : ℝ) := by
    rw [le_div_iff₀ hp]; linarith [dot_self_nonneg u]
  have h2 : n * dot u u / (n - 1 : ℝ) ≤ 12 / 11 * dot u u := by
    rw [div_le_iff₀ hp]; nlinarith [dot_self_nonneg u]
  constructor <;> linarith [dot_self_nonneg v]

lemma err_mean (hd : 0 < d)
    (hi : E (fun x y => let z := |form a b x y| / d; z * (z-1)^2) < 0.013) :
    E (fun x y => err (form a b x y / d) ^ 2) < 0.026 := by
  have hh := E_mono (fun x y => err_upper (form a b x y / d))
  simp only [abs_div, abs_of_pos hd, mul_assoc (2 : ℝ), E_mul_left] at hh
  dsimp only at hi
  linarith

lemma residue_parity (h : Residue a b d l k u v) (he : Even n)
    (h₁ : E (fun x y => err (form a b x y / d) ^ 2) < 0.026)
    (h₂ : E (fun x y => form u v x y ^ 2) < 3 / 44) :
    Even ((∑ i, l i) + ∑ i, k i) := by
  by_contra hodd
  have hpt (x : Slice n) (y : Cube q) : (1 : ℝ) / 4 ≤
      2 * err (form a b x y / d) ^ 2 + 2 * form u v x y ^ 2 := by
    obtain ⟨j, hj⟩ := h.level he x y
    set z := form a b x y / d
    set M : ℤ := (∑ i, l i) + ∑ i, k i
    let J : ℤ := M + 2 * (j - round z)
    have hne : J ≠ 0 := by
      intro h0
      exact hodd ⟨round z - j, by unfold J at h0; omega⟩
    have hj1 : (1 : ℝ) ≤ |(J : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h3 := pow_le_pow_left₀ (by norm_num) hj1 2
    have heq : (J : ℝ) = 2 * (err z - form u v x y) := by
      unfold J err
      rw [Int.cast_add, Int.cast_mul, Int.cast_sub]; norm_num; linarith
    rw [sq_abs, heq] at h3
    linarith [sq_nonneg (err z + form u v x y)]
  have hh := E_mono hpt
  rw [E_const, E_add, E_mul_left, E_mul_left] at hh
  linarith

lemma residue_small (h : Residue a b d l k u v) (hn : 12 ≤ n) (he : Even n)
    (ha : ∑ i, a i = 0) (h₁ : E (fun x y => err (form a b x y / d) ^ 2) < 0.026) :
    Even ((∑ i, l i) + ∑ i, k i) ∧ E (fun x y => form u v x y ^ 2) < 0.031 := by
  have hu := h.sum_zero ha
  have h₂ := (second_range hn he hu h.small).2
  have hp := residue_parity h he h₁ h₂
  refine ⟨hp, ?_⟩
  obtain ⟨i, hi⟩ := hp
  have hpt (x : Slice n) (y : Cube q) : form u v x y ^ 2 - 27 / 16 * form u v x y ^ 4 ≤
      err (form a b x y / d) ^ 2 := by
    obtain ⟨j, hj⟩ := h.level he x y
    rw [hi, Int.cast_add] at hj
    have heq : err (form a b x y / d) = form u v x y - ((round (form a b x y / d) - i - j : ℤ) : ℝ) := by
      rw [err, Int.cast_sub, Int.cast_sub]; linarith
    rw [heq]
    exact err_lower _ _
  have hh := E_mono hpt
  rw [E_sub, E_mul_left] at hh
  have h4 := form_fourth (by omega : 4 ≤ n) he hu v
  set X := E (fun x y => form u v x y ^ 2)
  by_contra! hx
  linarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1 - 81 / 16 * (X + 0.031) by linarith)]

end
end Halfspace.Y
