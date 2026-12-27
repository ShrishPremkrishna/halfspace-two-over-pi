import Half.SelGainFull

/-! # Explicit cost of truncating the central polynomial -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Filter
noncomputable section

lemma bell_nonneg {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ bell k z := by
  unfold bell normal
  positivity

lemma bell_mills {R : ℝ} (hR : 0 < R) :
    (∫ z in Set.Ioi R, bell 0 z) ≤ normal R/(π^2*R) := by
  calc
    _ ≤ ∫ z in Set.Ioi R, bell 1 z / (π*R) := by
      refine setIntegral_mono_on (bell_int 0).integrableOn
        ((bell_int 1).div_const _).integrableOn measurableSet_Ioi ?_
      intro z hz
      rw [bell, bell, pow_one, pow_zero, one_mul, le_div_iff₀ (by positivity)]
      have hp : 0 ≤ normal z := (exp_pos _).le
      rw [mul_comm (normal z)]
      gcongr
      exact le_of_lt hz
    _ = _ := by
      rw [integral_div, bell_eq 1, integral_const_mul, moment_tail (by positivity), normal]
      field_simp

def tailSecond (R : ℝ) := normal R/(π^2*R) + bell 1 R/π

def tailFourth (R : ℝ) := 3*tailSecond R + bell 3 R/π

def truncation (β R : ℝ) := 1/6*tailSecond R + (2*β/45)*tailFourth R

lemma truncation_bound {R D β : ℝ} (hR : 0 < R) (hD : R ≤ D) (hβ : 0 ≤ β) :
    (∫ z in Set.Ioi D, 1/6*bell 2 z + (2*β/45)*bell 4 z) ≤ truncation β R := by
  have hi (k : ℕ) (c : ℝ) : Integrable (fun z => c*bell k z) := (bell_int k).const_mul c
  have h₂ : (∫ z in Set.Ioi R, bell 2 z) ≤ tailSecond R := by
    erw [bell_step 0]
    rw [Nat.cast_zero, zero_add, one_mul]
    exact add_le_add (bell_mills hR) le_rfl
  have h₄ : (∫ z in Set.Ioi R, bell 4 z) ≤ tailFourth R := by
    erw [bell_step 2]
    norm_num
    unfold tailFourth
    gcongr
  calc
    _ ≤ ∫ z in Set.Ioi R, 1/6*bell 2 z + (2*β/45)*bell 4 z := by
      refine setIntegral_mono_set ((hi 2 _).add (hi 4 _)).integrableOn ?_
        (Set.Ioi_subset_Ioi hD).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hp := (hR.trans hz).le
      exact add_nonneg (mul_nonneg (by norm_num) (bell_nonneg hp _))
        (mul_nonneg (by positivity) (bell_nonneg hp _))
    _ ≤ _ := by
      rw [integral_add (hi 2 _).integrableOn (hi 4 _).integrableOn, integral_const_mul,
        integral_const_mul, truncation]
      gcongr

lemma gain_truncated {b R D β : ℝ} (hb : 0 < b) (hβ : b^2 ≤ β) (hR : 0 < R) (hD : R ≤ D) :
    kappa * fullGain (b^2) - truncation β R ≤ ∫ z in Set.Ioc 0 D, gainAt (b^2) z := by
  have h₀ := hR.trans_le hD
  have hi := gain_int (b^2)
  have htail : (∫ z in Set.Ioi D, gainAt (b^2) z) ≤ truncation β R := by
    refine le_trans ?_ (truncation_bound hR hD ((sq_nonneg b).trans hβ))
    refine setIntegral_mono_on hi.integrableOn
      (((bell_int 2).const_mul (1/6:ℝ)).add ((bell_int 4).const_mul (2*β/45))).integrableOn
      measurableSet_Ioi ?_
    intro z hz
    have hp := h₀.trans hz
    refine (gain_upper hb hp).trans ?_
    have := bell_nonneg hp.le 4
    gcongr
  have he := gain_full (b^2)
  rw [← Set.Ioc_union_Ioi_eq_Ioi h₀.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi hi.integrableOn hi.integrableOn] at he
  linarith

end
end Halfspace.Two.Sel
