import Half.TestGuard

/-! # Normalized light-test threshold (BlocksShort §9)

All quantities are multiplied by 1/P = √(π d / 2). The only cube
counts needed here are Z, M and the first moments on strict levels.
The pair tilt and the unrotated test share the same drift allowance.
-/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {k : Fin n → ℤ} {w : Fin n → ℕ} {g : Groups}

noncomputable section

def normFactor (k : Fin n → ℤ) := √(π * mass k / 2)
def tied (k : Fin n → ℤ) (f : Cube n → ℝ) := normFactor k * ties k f

lemma norm_pos (hd : 0 < mass k) : 0 < normFactor k := by unfold normFactor; positivity

lemma norm_sq (hd : 0 < mass k) : normFactor k ^ 2 = π * mass k / 2 := by
  exact sq_sqrt (by positivity)

structure LightBounds (k : Fin n → ℤ) (z y : ℝ) : Prop where
  pos : 0 < mass k
  nonzero : 0 < prob k
  mass_lower : z ≤ normFactor k * prob k
  threshold : ∀ v, dot (vec k) v = 0 → dot v v = 1 →
    normFactor k * √((mass k + 0.70^2)*(2/π)) <
      normFactor k * F (vec k) + 0.70 * (normFactor k * drift k v + y)

structure Low (k : Fin n → ℤ) (v : Fin n → ℝ) (y : ℝ) : Prop where
  perp : dot (vec k) v = 0
  unit : dot v v = 1
  strict : ∀ x, lin (vec k) x = 0 → lin v x ≠ 0
  test : ∀ u, dot (vec k) u = 0 → dot u u = 1 → Safe 0.70 (vec k) v u →
    tied k (fun x => Real.sign (lin v x) * lin u x) < y

lemma Low.self {v : Fin n → ℝ} {y : ℝ} (h : Low k v y) :
    tied k (fun x => |lin v x|) < y := by
  simpa only [sign_mul_self'] using h.test v h.perp h.unit (safe_self _ _ _)

theorem low_of_failure {z y : ℝ} (h : LightBounds k z y) (hf : ¬ Stable k 0.70) :
    ∃ v, Low k v y := by
  unfold Stable at hf
  push Not at hf
  obtain ⟨w,ho,hw,hs,hbad⟩ := hf
  have hn : w ≠ 0 := by
    rintro rfl
    rw [add_zero] at hs
    exact h.nonzero.ne' (prob_zero hs)
  have hp := hat_pos hn
  have hd : √(dot w w) ≤ 0.70 := (sqrt_le_iff).mpr ⟨by norm_num, hw⟩
  have he : √(dot w w) • hat w = w := by
    rw [hat, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  refine ⟨hat w, ?_, hat_self hn, ?_, ?_⟩
  · rw [hat, dot_smul_right, ho, mul_zero]
  · intro x hx hv
    apply hs x
    rw [lin_add, hx, zero_add, ← he, lin_smul, hv, mul_zero]
  · intro u hu hu' ha
    have ht := switch_test hp hd le_rfl (by rwa [he]) ha hu hu'
    rw [he] at ht
    have hl := ht.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ mass k + 0.70^2 from by have := h.pos; positivity)))
    have hh := (mul_le_mul_of_nonneg_left hl (norm_pos h.pos).le).trans_lt (h.threshold u hu hu')
    rw [show support (vec k) (hat w) u =
      drift k u + ties k (fun x => Real.sign (lin (hat w) x) * lin u x) from rfl] at hh
    unfold tied
    linarith only [hh]

lemma drift_sq (hw : Matches w g) (he : total g = 2 * center g)
    (hd : 0 < energy g) (hz : 0 < count g) {v : Fin n → ℝ}
    (ho : dot (vec (block w)) v = 0) (hu : dot v v = 1) :
    (drift (block w) v)^2 ≤ (errSq g : ℝ) / ((energy g : ℝ) * 2^size g)^2 := by
  let c := (first g : ℝ) / (energy g * (count g : ℝ))
  have hc := dot_cs (residual (block w) 0 c) v
  have ha : aux (block w) 0 v = 0 := by simp [aux, cond, ties]
  rw [residual_dot _ ho, ha, sub_zero, hw.prob_eq he, hu, mul_one,
    show dot (residual (block w) 0 c) (residual (block w) 0 c) = _ from hw.err_eq he hd hz] at hc
  have h₁ : 0 < (energy g : ℝ) := by exact_mod_cast hd
  have h₂ : 0 < (count g : ℝ) := by exact_mod_cast hz
  field_simp at hc ⊢
  exact hc

end
end Halfspace.Two.Test
