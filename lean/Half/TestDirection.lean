import Half.TestTilt

/-! # Projecting a signed pair and constructing its orthogonal remainder -/
namespace Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v b : Fin n → ℝ} {r y : ℝ}

def length (k : Fin n → ℤ) (b : Fin n → ℝ) := √(dot (project k b) (project k b))
def direction (k : Fin n → ℤ) (b : Fin n → ℝ) := hat (project k b)

lemma pair_length (hd : 0 < mass k) (hb : IsPair b) :
    length k b ^ 2 = 2 - dot (vec k) b ^ 2 / mass k := by
  rw [length, sq_sqrt (dot_self_nonneg _), project_sq hd, hb.dot_self]

lemma length_bound (hd : 0 < mass k) (hb : IsPair b) : length k b ≤ √2 := by
  unfold length
  rw [project_sq hd, hb.dot_self]
  exact sqrt_le_sqrt (sub_le_self _ (by positivity))

lemma direction_perp (hd : 0 < mass k) (b : Fin n → ℝ) :
    dot (vec k) (direction k b) = 0 := by
  rw [direction, hat, dot_smul_right, project_perp hd, mul_zero]

lemma direction_lin {x : Cube n} (hx : lin (vec k) x = 0) (b : Fin n → ℝ) :
    lin (direction k b) x = (length k b)⁻¹ * lin b x := by
  rw [direction, hat, lin_smul, project_lin hx]; rfl

lemma direction_unit (hn : 0 < length k b) :
    dot (direction k b) (direction k b) = 1 := by
  apply hat_self
  intro h
  simp [length,h] at hn

lemma direction_pair (hn : 0 < length k b) (hb : IsPair b) {x : Cube n}
    (hx : lin (vec k) x = 0) :
    Real.sign (lin (direction k b) x) = length k b / 2 * lin (direction k b) x := by
  rw [direction_lin hx, show Real.sign ((length k b)⁻¹ * lin b x) = Real.sign (lin b x) by
    exact sign_smul (inv_pos.mpr hn) _, sign_pair (pair_vals hb x)]
  field_simp

lemma block_gap {w : Fin n → ℕ} {t : ℕ} (ht : ∑ i, w i = 2*t)
    (x : Cube n) (hx : lin (vec (block w)) x ≠ 0) : 2 ≤ |lin (vec (block w)) x| := by
  rw [ne_eq, block_zero ht] at hx
  rw [block_lin ht, le_abs]
  rcases lt_or_gt_of_ne hx with h|h
  · right
    have he : (level w x : ℝ) + 1 ≤ t := by exact_mod_cast h
    linarith
  · left
    have he : (t : ℝ) + 1 ≤ level w x := by exact_mod_cast h
    linarith

lemma direction_limited (hd : 0 < mass k) (hn : 0 < length k b) (hb : IsPair b)
    (hg : ∀ x, lin (vec k) x ≠ 0 → 2 ≤ |lin (vec k) x|)
    (hs : 0.70 * (1 + |dot (vec k) b| / mass k) ≤ r * length k b) :
    Limited k (direction k b) r := by
  intro x hx
  have he : |lin b x| ≤ |lin (vec k) x| := by
    refine le_trans ?_ (hg x hx)
    rcases pair_vals hb x with h|h|h <;> norm_num [h]
  have ht := abs_sub (lin b x) (dot (vec k) b / mass k * lin (vec k) x)
  rw [abs_mul, abs_div, abs_of_pos hd] at ht
  rw [direction, hat, lin_smul, project, lin_sub, lin_smul, abs_mul, abs_inv]
  change 0.70 * (|length k b|⁻¹ * _) ≤ _
  rw [abs_of_pos hn, ← mul_assoc, mul_comm (0.70:ℝ), mul_assoc, inv_mul_le_iff₀ hn]
  linarith only [ht,he,mul_le_mul_of_nonneg_right hs (abs_nonneg (lin (vec k) x))]

lemma Low.decompose (hl : Low k v y) (hd : 0 < mass k) (hb : IsPair b)
    (hn : 0 < length k b) (hx : ∃ x, lin (vec k) x = 0 ∧ lin b x = 0) :
    ∃ u β, Tilt k v (direction k b) u (length k b) (dot v (direction k b)) β := by
  let e := direction k b
  let α := dot v e
  let s := v - α • e
  have he : dot e e = 1 := direction_unit hn
  have hp : dot (vec k) e = 0 := direction_perp hd b
  have hα : dot v e = α := rfl
  have hn' : s ≠ 0 := by
    intro hz
    obtain ⟨x,hk,hb'⟩ := hx
    have hv : v = α • e := sub_eq_zero.mp hz
    apply hl.strict x hk
    rw [hv, lin_smul, direction_lin hk, hb', mul_zero, mul_zero]
  have hs := hat_pos hn'
  refine ⟨hat s, √(dot s s), hn, hp, ?_, he, hat_self hn', ?_, ?_, hs, ?_,
    fun x hx => direction_pair hn hb hx⟩
  · have hks : dot (vec k) s = 0 := by
      rw [show s = v - α • e from rfl, dot_sub_right, dot_smul_right, hp, hl.perp,
        mul_zero, sub_zero]
    rw [hat, dot_smul_right, hks, mul_zero]
  · have hes : dot e s = 0 := by
      rw [show s = v - α • e from rfl, dot_sub_right, dot_smul_right, he, mul_one,
        dot_comm e v, hα, sub_self]
    change dot e (hat s) = 0
    rw [hat, dot_smul_right, hes, mul_zero]
  · change α^2 + _ = 1
    rw [sq_sqrt (dot_self_nonneg _)]
    unfold s
    rw [dot_sub_self, dot_smul_right, dot_smul_left, dot_smul_right, he, hα, hl.unit]
    ring
  · rw [hat, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    exact (add_sub_cancel _ _).symm

end
end Halfspace.Two.Test
