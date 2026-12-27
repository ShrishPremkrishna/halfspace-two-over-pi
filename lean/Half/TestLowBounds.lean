import Half.TestLowTail

/-! # Low-ratio analytic bounds without a finite profile -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b l r c W : ℝ}

lemma retained_ones (hd : 0 < mass k) (hw : W^2*mass k ≤ ((ones k).card:ℝ)) :
    Nonempty (Retained (unitBlock k) W (endpointX k)) := by
  have he (i) (hi : i ∈ ones k) : |unitBlock k i| = 1/√(mass k) := by
    have ha := (mem_filter.mp hi).2
    rw [unit_abs,show |vec k i| = 1 by simpa [vec] using
      (show ((k i).natAbs:ℝ) = 1 by exact_mod_cast ha)]
  refine ⟨ones k,?_,?_⟩
  · have hf (i) (hi : i ∈ ones k) : unitBlock k i ^ 2 = 1/mass k := by
      rw [← sq_abs,he i hi,div_pow,sq_sqrt hd.le,one_pow]
    rw [sum_congr rfl hf,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ hd]
    exact hw
  intro i hi
  rw [he i hi,endpointX]
  field_simp
  exact le_rfl

lemma unit_fourth (hd : 0 < mass k) :
    ∑ i, unitBlock k i ^ 4 = (∑ i, vec k i ^ 4)/mass k ^ 2 := by
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← Even.pow_abs (by decide : Even (4:ℕ)),unit_abs,div_pow,
    Even.pow_abs (by decide : Even (4:ℕ)),show √(mass k)^4 = mass k^2 by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hd.le]]

namespace LowData
variable (h : LowData k b l)
include h

lemma unit_cut (i : Fin n) : (1.57/b)*|vec k i| ≤ 1.57 := by
  have hp : 0 < b := by linarith only [h.three]
  exact (mul_le_mul_of_nonneg_left (h.bound i) (by positivity : 0 ≤ 1.57/b)).trans_eq
    (div_mul_cancel₀ _ hp.ne')

lemma radian : 0 < 1.57/b ∧ 1.57/b ≤ 1 := by
  have hp : 0 < b := by linarith only [h.three]
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith only [h.three])⟩

lemma x_cut : 5.3 ≤ √(mass k)*(1.57/b) := by
  have he := h.cutoff.1
  linarith only [he]

lemma y_ones : (0.79*√(mass k))^2 ≤ ((ones k).card:ℝ) := by
  rw [mul_pow,sq_sqrt h.pos.le]
  linarith only [h.frequent,h.pos]

lemma low_mass :
    1-(1+l)/mass k/2-0.00002 ≤ normFactor k * prob k := by
  have hd := h.pos
  have hn := h.nonneg
  have hw : 0.79^2*mass k ≤ ((ones k).card:ℝ) := by linarith only [h.frequent,hd]
  obtain ⟨hr⟩ := retained_ones hd hw
  refine MassTest.lower ?_ h.even hd hr (by norm_num)
  refine ⟨√(mass k)*(1.57/b),(1+l)/mass k,by linarith only [h.x_cut],?_,by positivity,?_,?_,?_⟩
  · unfold endpointX
    exact mul_le_mul_of_nonneg_left (by linarith only [h.radian.2,pi_gt_three]) (sqrt_nonneg _)
  · rw [unit_fourth hd,h.fourth]
    field_simp
    exact le_rfl
  · intro i
    rw [unit_abs,mul_comm _ (1.57/b),mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr hd).ne']
    exact h.unit_cut i
  have hy : 5.3 ≤ √(mass k)*(1.57/b)*0.79 := by linarith only [h.cutoff.1]
  rw [← div_div _ _ (0.79:ℝ)]
  have he := div_le_div_of_nonneg_right (low_bell_tail hy) (by norm_num : (0:ℝ) ≤ 0.79)
  linarith only [low_bell_tail h.x_cut,he]

lemma low_mean :
    mass k - 0.251 + 0.0814*l - 0.00002 ≤ normFactor k * F (vec k) := by
  have hp := h.pos
  have he := long_gain (by linarith only [h.large] : 162 ≤ mass k) h.even h.radian.1
    (by linarith only [h.radian.2]) h.unit_cut (mul_nonneg h.nonneg hp.le)
    (by rw [h.fourth]; linarith) (by positivity) h.y_ones
  have hg := second_factor_cost h.large h.x_cut (mul_le_mul_of_nonneg_right h.ratio hp.le)
  have hm := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ l*mass k/(12*mass k) by have := h.nonneg; positivity)
  rw [show l*mass k/(12*mass k) = l/12 by field_simp] at hm he
  apply le_of_mul_le_mul_right _ area_pos
  linarith only [hm,he,long_sin_cost hp h.radian.1 h.radian.2 h.cutoff.1 h.cutoff.2]

lemma low_drift {v : Fin n → ℝ} (ho : dot (vec k) v = 0) (hv : dot v v = 1)
    (hc : 0 < c) (hu : c^2 ≤ mass k-b^2) (r : ℝ) :
    |normFactor k * drift k v| ≤ driftCost k r c + 0.00002 := by
  have hp := h.pos
  have he := long_drift hp h.even ho hv h.radian.1
    (by linarith only [h.radian.2,pi_gt_three])
    (fun i => (h.unit_cut i).trans (by norm_num)) hc
    (fun i => hu.trans (sub_le_sub_left (by rw [← sq_abs]
                                            exact pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2) _))
    r (by positivity) (by linarith only [h.cutoff.1]) h.y_ones
  apply le_of_mul_le_mul_right _ area_pos
  linarith only [he,long_tail_cost h.cutoff.1 h.cutoff.2]

lemma light_bounds (hc : 0 < c) (hu : c^2 ≤ mass k-b^2) (r : ℝ) {p y : ℝ}
    (hp : 0 < p) (hz : p ≤ 1-(1+l)/mass k/2-0.00002)
    (hy : 0.49602 - 0.0814*l + 0.70*(driftCost k r c + 0.00002) < 0.70*y) :
    LightBounds k p y := by
  have hd := h.pos
  have hm := hz.trans h.low_mass
  refine ⟨hd,pos_of_mul_pos_right (hp.trans_le hm) (norm_pos hd).le,hm,?_⟩
  intro v ho hv
  refine lt_of_le_of_lt (target_upper hd _) ?_
  linarith only [hy,h.low_mean,(abs_le.mp (h.low_drift ho hv hc hu r)).1]

end LowData
end
end Halfspace.Two.Test
