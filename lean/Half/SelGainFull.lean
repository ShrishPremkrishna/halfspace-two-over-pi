import Half.SelGain

/-! # Full integral of the central polynomial -/

namespace Halfspace.Two.Sel
open Real MeasureTheory
noncomputable section

def kappa := √(2/π)

lemma kappa_pos : 0 < kappa := by unfold kappa; positivity

lemma bell_eq (k : ℕ) : bell k = fun z => π^k*monomial (π^2/2) k z := by
  funext z
  rw [bell, mul_pow, mul_assoc]
  rfl

lemma bell_int (k : ℕ) : Integrable (bell k) := by
  rw [bell_eq]
  exact (monomial_int (by positivity) k).const_mul _

lemma bell_step (k : ℕ) (R : ℝ) :
    (∫ z in Set.Ioi R, bell (k+2) z) =
      (k+1 : ℝ)*(∫ z in Set.Ioi R, bell k z) + bell (k+1) R / π := by
  simp only [bell_eq, integral_const_mul]
  rw [moment_recurrence (by positivity) (k+1), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    pow_add π k 2, pow_succ π k]
  field_simp

lemma bell_pair (k : ℕ) :
    (∫ z in Set.Ioi 0, bell (k+2) z) = (k+1 : ℝ)*(∫ z in Set.Ioi 0, bell k z) := by
  rw [bell_step, show bell (k+1) 0 = 0 by simp [bell], zero_div, add_zero]

lemma bell_zero : (∫ z in Set.Ioi 0, bell 0 z) = kappa/2 := by
  simp only [bell, pow_zero, one_mul, normal]
  rw [integral_gaussian_Ioi, show π/(π^2/2) = 2/π by field_simp]
  rfl

lemma gain_int (β : ℝ) : Integrable (gainAt β) := by
  exact ((((((bell_int 2).const_mul _).add ((bell_int 4).const_mul _)).sub'
    ((bell_int 6).const_mul _)).sub' ((bell_int 8).const_mul _)).add
    ((bell_int 10).const_mul _)).sub' ((bell_int 14).const_mul _)

lemma gain_integral (β : ℝ) (E : Set ℝ) :
    (∫ z in E, gainAt β z) = gain β (fun k => ∫ z in E, bell k z) := by
  have hi (k : ℕ) (c : ℝ) : IntegrableOn (fun z => c*bell k z) E :=
    ((bell_int k).const_mul c).integrableOn
  have hadd {f g : ℝ → ℝ} (hf : Integrable f (volume.restrict E)) (hg : Integrable g (volume.restrict E)) :
      Integrable (fun z => f z + g z) (volume.restrict E) := Integrable.add hf hg
  have h₂ := hadd (hi 2 (1/6)) (hi 4 (2*β/45))
  have h₄ := h₂.sub' (hi 6 (β/144))
  have h₆ := h₄.sub' (hi 8 (β^2/270))
  have h₈ := hadd h₆ (hi 10 (β^2/5184-β^3/2025))
  simp only [gainAt, gain]
  rw [integral_sub h₈ (hi 14 _), integral_add h₆ (hi 10 _), integral_sub h₄ (hi 8 _),
    integral_sub h₂ (hi 6 _), integral_add (hi 2 _) (hi 4 _)]
  simp only [integral_const_mul]

def fullGain (β : ℝ) := 1/12 + 7/480*β - 119/1152*β^2 - 46529/92160*β^3

theorem gain_full (β : ℝ) :
    (∫ z in Set.Ioi 0, gainAt β z) = kappa * fullGain β := by
  rw [gain_integral]
  simp only [gain, fullGain]
  erw [bell_pair 12, bell_pair 10, bell_pair 8, bell_pair 6, bell_pair 4,
    bell_pair 2, bell_pair 0, bell_zero]
  norm_num
  ring

theorem fullGain_lower {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ 0.08) :
    1/12 ≤ fullGain β := by
  have h₂ := mul_le_mul_of_nonneg_left h₁ h₀
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg β)
  unfold fullGain
  linarith

end
end Halfspace.Two.Sel
