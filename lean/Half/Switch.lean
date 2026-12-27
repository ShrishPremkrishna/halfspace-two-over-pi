import Half.Geometry
import Half.Projection

/-! # Off-tie switches for two different test directions

The actual form is H + δ V. The direction Z in the test H + μ Z can
differ from V if it preserves the new sign at every off-tie switch. -/
namespace Halfspace.Two

open Real Finset
variable {n : ℕ} {H V Z : Fin n → ℝ} {R δ μ : ℝ}

/-- A sufficient condition uniform over 0 < δ ≤ R ≤ μ.
Allow a positive common denominator β in the comparison multiplier σ/β. -/
def Safe (R : ℝ) (H V Z : Fin n → ℝ) : Prop :=
  ∃ β σ : ℝ, 0 < β ∧ β ≤ σ ∧ ∀ x, lin H x ≠ 0 →
    R * |β * lin Z x - σ * lin V x| ≤ (σ - β) * |lin H x|

lemma safe_self (R : ℝ) (H V : Fin n → ℝ) : Safe R H V V :=
  ⟨1, 1, one_pos, le_rfl, fun _ _ => by simp⟩

private lemma switch_pos {D v z β σ : ℝ} (hd : 0 < D) (hδ : 0 < δ)
    (hdR : δ ≤ R) (hr : R ≤ μ) (hb : 0 < β) (hs : β ≤ σ)
    (h : R * |β*z - σ*v| ≤ (σ-β) * |D|) (hv : D + δ*v < 0) :
    D + μ*z ≤ 0 := by
  rw [abs_of_pos hd] at h
  have hm := hdR.trans hr
  have ht : δ * (β*z-σ*v) ≤ (σ-β)*D :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le).trans
      ((mul_le_mul_of_nonneg_right hdR (abs_nonneg _)).trans h)
  apply nonpos_of_mul_nonpos_left _ (mul_pos hδ hb)
  have hp := hb.trans_le hs
  have hμ := hδ.trans_le hm
  linarith only [mul_le_mul_of_nonneg_left ht hμ.le,
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hμ hp).le hv.le,
    mul_nonneg (sub_nonneg.mpr hm) (mul_pos hb hd).le]

lemma switch_point {D v z β σ : ℝ} (hd : D ≠ 0) (hδ : 0 < δ)
    (hdR : δ ≤ R) (hr : R ≤ μ) (hb : 0 < β) (hs : β ≤ σ)
    (h : R * |β*z - σ*v| ≤ (σ-β) * |D|) (hv : D + δ*v ≠ 0) :
    Real.sign D * (D + μ*z) ≤ Real.sign (D + δ*v) * (D + μ*z) := by
  rcases lt_or_gt_of_ne hd with hd | hd <;> rcases lt_or_gt_of_ne hv with hv | hv
  · rw [Real.sign_of_neg hd, Real.sign_of_neg hv]
  · have h' : R * |β*(-z) - σ*(-v)| ≤ (σ-β) * |-D| := by
      rw [show β*(-z) - σ*(-v) = -(β*z - σ*v) by ring, abs_neg, abs_neg]
      exact h
    have hz := switch_pos (neg_pos.mpr hd) hδ hdR hr hb hs h' (by linarith)
    rw [Real.sign_of_neg hd, Real.sign_of_pos hv]
    linarith
  · have hz := switch_pos hd hδ hdR hr hb hs h hv
    rw [Real.sign_of_pos hd, Real.sign_of_neg hv]
    linarith
  · rw [Real.sign_of_pos hd, Real.sign_of_pos hv]

/-- The contribution on H = 0 retains the actual sign of V. -/
noncomputable def support (H V Z : Fin n → ℝ) :=
  Ex (fun x => Real.sign (lin H x) * lin Z x) +
  Ex (fun x => if lin H x = 0 then Real.sign (lin V x) * lin Z x else 0)

theorem switch_test (hδ : 0 < δ) (hdR : δ ≤ R) (hr : R ≤ μ)
    (hf : Strict (H + δ • V)) (hs : Safe R H V Z)
    (ho : dot H Z = 0) (hu : dot Z Z = 1) :
    F H + μ * support H V Z ≤ √((dot H H + μ^2) * W (H + δ • V)) := by
  obtain ⟨β, σ, hb, hs, h⟩ := hs
  have hn : dot (H + μ • Z) (H + μ • Z) = dot H H + μ^2 := by
    rw [dot_add_self, dot_smul_right, dot_smul_left, dot_smul_right, ho, hu]
    ring
  have hl := G.test_le (H + δ • V) (H + μ • Z)
  rw [hn] at hl
  refine le_trans ?_ hl
  rw [F, support, ← Ex_add, ← Ex_mul_left, ← Ex_add]
  apply Ex_mono
  intro x
  have hx := hf x
  rw [lin_add, lin_smul] at hx
  rw [lin_add, lin_smul, lin_add, lin_smul]
  split_ifs with hd
  · simp [hd, sign_smul hδ, mul_left_comm]
  · rw [add_zero, ← sign_mul_abs', mul_left_comm μ, ← mul_add]
    exact switch_point hd hδ hdR hr hb hs (h x hd) hx

end Halfspace.Two
