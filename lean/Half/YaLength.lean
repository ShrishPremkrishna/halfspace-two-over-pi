import Half.YaInteger
import Half.YcRadius

/-! # The integer vector has squared length two -/

namespace Halfspace.Y
open Real Finset
variable {n q : ℕ} {a u : Fin n → ℝ} {b v : Fin q → ℝ} {l : Fin n → ℤ} {k : Fin q → ℤ} {d : ℝ}

lemma weighted_norm {c : Fin n → ℝ} (h : u = a - (1/2 : ℝ) • c) :
    dot c c ≤ 5 * dot a a + 20 * dot u u := by
  have h1 : c = (2 : ℝ) • (a - u) := by rw [h]; module
  have h2 := dot_self_nonneg (a + (4:ℝ) • u)
  rw [dot_add_self, dot_smul_right, dot_smul_left, dot_smul_right] at h2
  rw [h1, dot_smul_left, dot_smul_right, dot_sub_self]
  linarith

lemma length_bound (h : Residue a b d l k u v) (hv : dot a a + dot b b = 1)
    (hd : 2 ≤ d ^ 2) (hs : dot u u + dot v v ≤ 0.031) :
    dot (centerZ l) (centerZ l) + energy k ≤ 3.12 := by
  have h₁ := weighted_norm h.left
  have h₂ := weighted_norm h.right
  rw [dot_smul_left, dot_smul_right, ← mul_assoc d⁻¹ d⁻¹, ← sq, inv_pow] at h₁ h₂
  rw [energy_dot k]
  have hd' : (d ^ 2)⁻¹ ≤ 1 / 2 := by rw [← one_div]; gcongr
  linarith [congrArg (fun x => (d^2)⁻¹ * x) hv]

lemma length_slice (h : Residue a b d l k u v) (hn : 12 ≤ n) (he : Even n)
    (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1)
    (hd : d = scale n (dot a a)) (hs : E (fun x y => form u v x y ^ 2) < 0.031) :
    dot (centerZ l) (centerZ l) < 4 - 16 / (n : ℝ) := by
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n : ℝ) := by linarith
  have h₁ := weighted_norm h.left
  rw [dot_smul_left, dot_smul_right, ← mul_assoc d⁻¹ d⁻¹, ← sq, inv_pow, ← div_eq_inv_mul] at h₁
  have h₂ : dot a a / d ^ 2 ≤ (n - 2 : ℝ) / (2 * n) := by
    have hd' : 0 < d := by rw [hd]; exact scale_pos (by omega) (dot_self_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by positivity), hd, scale_sq (by omega) (dot_self_nonneg _)]
    have ht : 0 < (n : ℝ) - 2 := by linarith
    field_simp
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1 - dot a a by linarith [dot_self_nonneg b])]
  have h₃ : n * dot u u < 0.031 * (n - 1 : ℝ) := by
    rw [form_second he (h.sum_zero ha)] at hs
    exact (div_lt_iff₀ (by linarith : (0:ℝ) < n-1)).mp (by linarith [dot_self_nonneg v])
  refine lt_of_le_of_lt (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num)) le_rfl)) ?_
  field_simp
  linarith

lemma length_cases (h : Residue a b d l k u v) (hn : 12 ≤ n) (he : Even n)
    (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1) (hd : d = scale n (dot a a))
    (hl : |∑ i, (l i : ℝ)| ≤ (n:ℝ) / 2) (hs : E (fun x y => form u v x y ^ 2) < 0.031) :
    energy l + energy k < 4 := by
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h₀ := (second_range hn he (h.sum_zero ha) h.small).1.trans hs.le
  have hd' : 2 ≤ d ^ 2 := by
    have h1 := (scale_limits (by omega : 4 ≤ n) hv).1
    rw [hd]
    exact (sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) h1 2)
  have h₁ := length_bound h hv hd' h₀
  have h₂ := length_slice h hn he ha hv hd hs
  by_contra! hh
  rcases energy_gap k with hk | hk
  · have h₃ := projected_lower (by omega : 0 < n) hl (a := 4) (by linarith) (by linarith)
    norm_num at h₃
    linarith
  have hk4 : energy k ≤ 3.12 := by linarith [dot_self_nonneg (centerZ l)]
  have h₃ := projected_lower (by omega : 0 < n) hl (a := 4 - energy k) (by linarith) (by linarith)
  have h₄ : (4 - energy k) ^ 2 / n ≤ 0.75 := by rw [div_le_iff₀ hn0]; nlinarith
  linarith

lemma projected_close (h : Residue a b d l k u v) (hn : 12 ≤ n) (he : Even n)
    (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1) (hd : d = scale n (dot a a))
    (hs : E (fun x y => form u v x y ^ 2) < 0.031) :
    dot (a - (d/2) • centerZ l) (a - (d/2) • centerZ l) +
      dot (b - (d/2) • liftZ k) (b - (d/2) • liftZ k) ≤ 2.4 * 0.031 := by
  have hd0 : 0 < d := hd.symm ▸ scale_pos (by omega : 4 ≤ n) (dot_self_nonneg _)
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hd2 : d ^ 2 ≤ 2.4 := by
    rw [hd]
    refine (scale_limits (by omega : 4 ≤ n) hv).2.trans ?_
    have : 2 / (n - 2 : ℝ) ≤ 0.2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hl : a - (d/2) • centerZ l = d • u := by
    rw [h.left, smul_sub, smul_smul, mul_inv_cancel₀ hd0.ne', one_smul, smul_smul, mul_one_div]
  have hr : b - (d/2) • liftZ k = d • v := by
    rw [h.right, smul_sub, smul_smul, mul_inv_cancel₀ hd0.ne', one_smul, smul_smul, mul_one_div]
  rw [hl, hr, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
    ← mul_add, ← mul_add, ← mul_assoc, ← sq]
  exact mul_le_mul hd2 ((second_range hn he (h.sum_zero ha) h.small).1.trans hs.le)
    (add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)) (by norm_num)

lemma length_two (h : Residue a b d l k u v) (hn : 12 ≤ n) (he : Even n)
    (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1) (hd : d = scale n (dot a a))
    (hl : |∑ i, (l i : ℝ)| ≤ (n:ℝ) / 2) (hs : E (fun x y => form u v x y ^ 2) < 0.031)
    (hp : Even ((∑ i, l i) + ∑ i, k i)) : energy l + energy k = 2 := by
  have h₁ := projected_close h hn he ha hv hd hs
  rcases total_cases hp with h0 | h2 | h4
  · have hkl : liftZ k = 0 := (dot_self_eq_zero _).mp (by rw [← energy_dot]; linarith [energy_nn l, energy_nn k])
    have hll : liftZ l = 0 := (dot_self_eq_zero _).mp (by rw [← energy_dot]; linarith [energy_nn l, energy_nn k])
    have hcl : centerZ l = 0 := by
      have he' (i : Fin n) : (l i : ℝ) = 0 := congrFun hll i
      funext i
      simp [centerZ, he']
    simp only [hcl, hkl, smul_zero, sub_zero, hv] at h₁
    norm_num at h₁
  · exact h2
  · exact absurd h4 (length_cases h hn he ha hv hd hl hs).not_ge

end Halfspace.Y
