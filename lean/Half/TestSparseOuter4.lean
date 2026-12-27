import Half.TestSparseLarge

/-! # Sharper physical arc for four odd coordinates up to ratio seven -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {t u y L w C : ℝ}

lemma charged_twos (hb : 12*w^2*mass k ≤ 16*mass k-(∑ i, vec k i ^ 4)-(odds k:ℝ)*64)
    (ht : 0 ≤ t) (hu : t ≤ π/2) (hy : 0 ≤ y) (h₁ : y ≤ t) (h₂ : y ≤ π/2-t) :
    (y*(w*√(mass k)))^2 ≤ distanceSq (t • vec k) := by
  have he := sum_le_sum (s := univ) fun i _ => twos_term (k i) ht hu hy h₁ h₂
  rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_filter,
    sum_const,nsmul_eq_mul,← mul_sum] at he
  have hn : 0 ≤ mass k := dot_self_nonneg _
  rw [distance_eq,mul_pow,mul_pow,sq_sqrt hn]
  simp only [Pi.smul_apply,smul_eq_mul,vec,mass,dot_self_eq,odds] at hb ⊢
  linarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg y)]

lemma charged_affine (hd : 0 < mass k) (hw : 0 < w) (hy : y ≤ u)
    (hl : t ≤ y*(w*√(mass k))-1.1) (ht : 0 < t)
    (he : bell t ≤ L*(t*w)) :
    √(mass k)*(∫ a in y..u, bell (a*(w*√(mass k))-1.1)) ≤ L := by
  have hb := affine_tail (ht.trans_le hl) hy (by positivity)
  refine (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)).trans ?_
  have hn : 0 ≤ L := nonneg_of_mul_nonneg_left ((bell_pos t).le.trans he) (by positivity)
  have hx := ht.trans_le hl
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ((bell_anti ht.le hl).trans he) (sqrt_nonneg (mass k)),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ L*w*√(mass k) by positivity)]

lemma physical_four (hd : 600 ≤ mass k) (hw : 0.84 ≤ w)
    (hm : 12*w^2*mass k ≤ 16*mass k-(∑ i, vec k i ^ 4)-(odds k:ℝ)*64)
    (he : bell (4.5*w-1.1) ≤ (1.25*L-0.00001)*((4.5*w-1.1)*w))
    (hL : 0 ≤ L) : Physical k L := by
  intro C f hc hf hb
  have hp : 0 < mass k := by linarith
  have hl : 308 ≤ mass k := by linarith
  have hw' : 0 < w := by linarith
  have hs : 24 ≤ √(mass k) := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hs' : 20 ≤ w*√(mass k) := by
    linarith only [mul_le_mul hw hs (by norm_num) hw'.le]
  let g := fun t => C*bell (t*(w*√(mass k))-1.1)
  have hg : Continuous g := by unfold g; fun_prop
  have hu : (0.4:ℝ) ≤ π/4 := by linarith only [pi_gt_three]
  have hv : π/4 ≤ back k 4.5 := by linarith only [pi_lt_d6,back_floor hl]
  have ha : back k 4.5 ≤ π/2 := (back_anti _ (by norm_num : (0:ℝ) ≤ 4.5)).trans_eq (back_base _)
  have h₁ : √(mass k)*(∫ t in (0.4:ℝ)..π/4, f t) ≤ C*0.00001 := by
    have hx := integral_mono_on hu (sub_arc hf (by norm_num) hu (hv.trans ha))
      (hg.intervalIntegrable _ _) (fun t ht => by
        have hh : 5.08 ≤ t*(w*√(mass k)) := by
          linarith only [mul_le_mul ht.1 hs' (by norm_num) (by linarith only [ht.1])]
        exact hb t ⟨ht.1,ht.2.trans (hv.trans ha)⟩ _ (by linarith) (.inl hh)
          (charged_twos hm (by linarith only [ht.1]) (ht.2.trans (hv.trans ha))
            (by linarith only [ht.1]) le_rfl (by linarith only [ht.2])))
    refine (mul_le_mul_of_nonneg_left hx (sqrt_nonneg _)).trans ?_
    unfold g
    rw [integral_const_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hc
    apply charged_affine (t := 6) hp hw' hu (by linarith only [hs']) (by norm_num)
    rw [show (6:ℝ) = micro 6000000 by norm_num [micro]]
    refine (bell_grid _).trans (le_trans (b := pico 16000) ?_ ?_)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast
        (by decide +kernel : upperExp (6000000^2) ≤ 16000)) (by norm_num)
    norm_num [pico,micro]
    linarith only [hw]
  have h₂ : √(mass k)*(∫ t in π/4..back k 4.5, f t) ≤ C*(1.25*L-0.00001) := by
    have hx := integral_mono_on hv (sub_arc hf (by positivity) hv ha)
      ((by fun_prop : Continuous fun t => g (π/2-t)).intervalIntegrable _ _) (fun t ht => by
        have hh : 3.63 ≤ (π/2-t)*(w*√(mass k)) := by
          have hy : 4.5 ≤ (π/2-t)*√(mass k) := by
            rw [← div_le_iff₀ (sqrt_pos.mpr hp)]
            unfold back at ht; linarith only [ht.2]
          linarith only [mul_le_mul hy hw (by norm_num) (by linarith)]
        have hp' : 5.08 ≤ (π/2-t)*(w*√(mass k)) ∨ 0.94 ≤ t := by
          rcases le_total 0.94 t with hh|hh
          · exact .inr hh
          left
          have hu' : 0.56 ≤ π/2-t := by linarith only [pi_gt_three,hh]
          linarith only [mul_le_mul hu' hs' (by norm_num) (by linarith only [hu'])]
        exact hb t ⟨hu.trans ht.1,ht.2.trans ha⟩ _ hh hp'
          (charged_twos hm (by linarith only [ht.1,pi_pos]) (ht.2.trans ha)
            (sub_nonneg.mpr (ht.2.trans ha)) (by linarith only [ht.1]) le_rfl))
    refine (mul_le_mul_of_nonneg_left hx (sqrt_nonneg _)).trans ?_
    rw [integral_comp_sub_left g (π/2)]
    unfold g
    rw [integral_const_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hc
    refine charged_affine hp hw' (by linarith only [hv]) ?_ (by linarith only [hw]) he
    rw [back,sub_sub_cancel,mul_comm w,← mul_assoc (4.5 / _),
      div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne']
  rw [← integral_add_adjacent_intervals (sub_arc hf (by norm_num) hu (hv.trans ha))
    (sub_arc hf (by positivity) hv ha)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left high_area (mul_nonneg hc hL)]

lemma physical_four_low (hd : 600 ≤ mass k) (hq : odds k ≤ 4)
    (hr : ∑ i, vec k i ^ 4 ≤ 5.5*mass k) : Physical k 0.0036 := by
  intro C f hc hf hb
  refine physical_four (w := 0.91) hd (by norm_num) ?_ ?_ (by norm_num) hc hf hb
  · linarith only [hd,hr,show (odds k:ℝ) ≤ 4 by exact_mod_cast hq]
  rw [show (4.5:ℝ)*0.91-1.1 = micro 2995000 by norm_num [micro]]
  refine (bell_grid _).trans (le_trans (b := pico 11400000000) ?_ (by norm_num [pico,micro]))
  exact div_le_div_of_nonneg_right (by exact_mod_cast
    (by decide +kernel : upperExp (2995000^2) ≤ 11400000000)) (by norm_num)

lemma physical_four_mid (hd : 600 ≤ mass k) (hq : odds k ≤ 4)
    (hr : ∑ i, vec k i ^ 4 ≤ 7*mass k) : Physical k 0.0101 := by
  intro C f hc hf hb
  refine physical_four (w := 0.84) hd (by norm_num) ?_ ?_ (by norm_num) hc hf hb
  · linarith only [hd,hr,show (odds k:ℝ) ≤ 4 by exact_mod_cast hq]
  rw [show (4.5:ℝ)*0.84-1.1 = micro 2680000 by norm_num [micro]]
  refine (bell_grid _).trans (le_trans (b := pico 27600000000) ?_ (by norm_num [pico,micro]))
  exact div_le_div_of_nonneg_right (by exact_mod_cast
    (by decide +kernel : upperExp (2680000^2) ≤ 27600000000)) (by norm_num)

end
end Halfspace.Two.Test
