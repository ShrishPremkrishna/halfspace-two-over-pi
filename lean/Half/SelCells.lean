import Half.Geometry
import Half.FlatTools

/-! # Positive cells on a ray (Select §§4, 23)

Frequencies are in units of π. The parity and Gaussian statements hold
before reflection and sorting. Rounding at a tie causes no problem because
the corresponding cosine vanishes. -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section

variable {n : ℕ} {a : Fin n → ℝ} {z z' : ℝ}

def product (a : Fin n → ℝ) (z : ℝ) := ∏ i, cos (π * z * a i)
def nearest (a : Fin n → ℝ) (z : ℝ) := fun i => round (z * a i)
def distSq (a : Fin n → ℝ) (z : ℝ) :=
  dot (z • a - vec (nearest a z)) (z • a - vec (nearest a z))

lemma nearest_error (a : Fin n → ℝ) (z : ℝ) (i : Fin n) :
    |z * a i - vec (nearest a z) i| ≤ 1 / 2 := abs_sub_round _

lemma dpi_eq (a : Fin n → ℝ) (z : ℝ) (i : Fin n) :
    dpi (π * z * a i) = π * |z * a i - vec (nearest a z) i| := by
  rw [dpi, mul_assoc, mul_div_cancel_left₀ _ pi_pos.ne', ← mul_sub, abs_mul,
    abs_of_pos pi_pos]
  rfl

lemma distSq_eq (a : Fin n → ℝ) (z : ℝ) :
    D a (π * z) ^ 2 = π ^ 2 * distSq a z := by
  rw [D_sq_eq, distSq, dot_self_eq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dpi_eq, mul_pow, sq_abs]
  rfl

lemma gaussian (a : Fin n → ℝ) (z : ℝ) :
    |product a z| ≤ exp (-(π ^ 2 / 2) * distSq a z) := by
  have h := abs_prod_cos_le a (π * z)
  rw [distSq_eq, show -(π ^ 2 * distSq a z) / 2 = -(π ^ 2 / 2) * distSq a z by ring] at h
  exact h

lemma positive_even (hp : 0 < product a z) : (∑ i, nearest a z i) % 2 = 0 := by
  have hprod (s : Finset (Fin n)) :
      ∏ i ∈ s, cos (dpi (π * z * a i)) =
        (-1 : ℝ) ^ (∑ i ∈ s, nearest a z i) * ∏ i ∈ s, cos (π * z * a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, zpow_add₀ (by norm_num),
        dpi, cos_abs, mul_comm π (↑(round _)), cos_sub_int_mul_pi, mul_assoc π,
        mul_div_cancel_left₀ _ pi_pos.ne']
      unfold nearest
      ring
  by_contra h
  have ho : Odd (∑ i, nearest a z i) := by rw [Int.odd_iff]; omega
  have e := hprod univ
  unfold product at hp
  simp only [← abs_cos_dpi, ← abs_prod, ho.neg_one_zpow, abs_of_pos hp] at e
  linarith

lemma nearest_mono (ha : ∀ i, 0 ≤ a i) (hz : z ≤ z') : nearest a z ≤ nearest a z' := by
  intro i
  rw [nearest, nearest, round_eq, round_eq]
  exact Int.floor_mono (by gcongr; exact ha i)

lemma nearest_nonneg (ha : ∀ i, 0 ≤ a i) (hz : 0 ≤ z) : 0 ≤ nearest a z := by
  intro i
  simpa [nearest] using nearest_mono ha hz i

lemma nearest_sorted (ha : Antitone a) (hz : 0 ≤ z) : Antitone (nearest a z) := by
  intro i j hij
  rw [nearest, nearest, round_eq, round_eq]
  exact Int.floor_mono (by gcongr; exact ha hij)

lemma distSq_split (ha : dot a a = 1) (z : ℝ) :
    distSq a z = (z - dot a (vec (nearest a z))) ^ 2 +
      (mass (nearest a z) - dot a (vec (nearest a z)) ^ 2) := by
  rw [distSq, dot_sub_self, dot_smul_left, dot_smul_right, ha, dot_smul_left, mass]
  ring

lemma positive_score (ha : ∀ i, 0 ≤ a i) (hz : 0 ≤ z)
    {i : Fin n} (hi : 1 / 2 ≤ z * a i) : 0 < dot a (vec (nearest a z)) := by
  have hi' : 0 < a i := pos_of_mul_pos_right (by linarith : 0 < z * a i) hz
  have hk : 1 ≤ nearest a z i := by
    rw [nearest, round_eq, Int.le_floor]
    push_cast
    linarith
  refine sum_pos' (fun j _ => mul_nonneg (ha j) ?_) ⟨i, mem_univ _, mul_pos hi' ?_⟩
  · unfold vec
    exact_mod_cast (show 0 ≤ nearest a z j from nearest_nonneg ha hz j)
  · unfold vec
    exact_mod_cast (show 0 < nearest a z i by omega)

lemma mass_pos_of_score {k : Fin n → ℤ} (hf : 0 < dot a (vec k)) : 0 < mass k := by
  refine lt_of_le_of_ne (dot_self_nonneg _) fun h => ?_
  rw [(dot_self_eq_zero _).mp h.symm, dot_zero_right] at hf
  exact lt_irrefl _ hf

/-- Convert a closed bound on perpendicular distance to a selection witness.
No square root or division is needed, even when the distance vanishes. -/
lemma contact_of_line {rows : List ContactRow} {k : Fin n → ℤ} {r : ℝ}
    (he : (∑ i, k i) % 2 = 0) (hr : 0 ≤ r) (hl : Listed rows k r)
    (hf : 0 < dot a (vec k))
    (hc : (mass k - dot a (vec k) ^ 2) * (mass k + r ^ 2) ≤ mass k * r ^ 2) :
    Contact rows a := by
  exact ⟨k, r, mass_pos_of_score hf, he, hr, hl, hf, by linarith only [hc]⟩

end
end Halfspace.Two.Sel
