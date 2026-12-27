import Half.TestSparsePhysical

/-! # Energy on the twos when at most six entries are odd -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {t u y L C : ℝ}

lemma twos_term (m : ℤ) (ht : 0 ≤ t) (_hu : t ≤ π/2)
    (hy : 0 ≤ y) (h₁ : y ≤ t) (h₂ : y ≤ π/2-t) :
    (16*(m:ℝ)^2-(m:ℝ)^4-(if m%2 = 1 then (64:ℝ) else 0))*y^2 ≤
      12*dpi (t*m)^2 := by
  split
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [sq_nonneg ((m:ℝ)^2-8)])
      (sq_nonneg _)).trans (by positivity)
  next h =>
    rcases (show m = 0 ∨ m.natAbs = 2 ∨ 4 ≤ m.natAbs by omega) with h₀|h₀|h₀
    · subst m; norm_num; positivity
    · have he : |(m:ℝ)| = 2 := by simpa using (show (m.natAbs:ℝ) = 2 by exact_mod_cast h₀)
      have hx : |t*m| = t*2 := by rw [abs_mul,abs_of_nonneg ht,he]
      have hh : 2*y ≤ dpi (t*m) := dpi_three_way _ (by linarith only [hx,h₁])
        (by linarith only [hx,h₂,pi_pos]) (.inl (by linarith only [hx,h₂]))
      rw [← Even.pow_abs (by decide : Even (4:ℕ)),← sq_abs (m:ℝ),he]
      linarith only [pow_le_pow_left₀ (by positivity) hh 2]
    have hf : (4:ℝ) ≤ |(m:ℝ)| := by
      simpa using (show (4:ℝ) ≤ m.natAbs by exact_mod_cast h₀)
    have hs := pow_le_pow_left₀ (by norm_num) hf 2
    rw [sq_abs] at hs
    exact (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (m:ℝ))])
      (sq_nonneg _)).trans (by positivity)

lemma twos_floor (hd : 350 ≤ mass k) (hq : odds k ≤ 6)
    (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k)
    (_ht : 0 ≤ t) (_hu : t ≤ π/2) (hy : 0 ≤ y) (h₁ : y ≤ t) (h₂ : y ≤ π/2-t) :
    (y*(0.75*√(mass k)))^2 ≤ distanceSq (t • vec k) := by
  have he := sum_le_sum (s := univ) fun i _ => twos_term (k i) _ht _hu hy h₁ h₂
  rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_filter,
    sum_const,nsmul_eq_mul,← mul_sum] at he
  have hn : 0 ≤ mass k := by linarith
  rw [distance_eq,mul_pow,mul_pow,sq_sqrt hn]
  have ho : (odds k:ℝ) ≤ 6 := by exact_mod_cast hq
  have hb : 12*0.75^2*mass k ≤ 16*mass k-(∑ i, vec k i ^ 4)-(odds k:ℝ)*64 := by
    linarith only [hr,hd,ho]
  simp only [Pi.smul_apply,smul_eq_mul,vec,mass,dot_self_eq,odds] at hb ⊢
  linarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg y)]

lemma twos_affine (hd : 350 ≤ mass k) (hy : y ≤ u)
    (hl : t ≤ y*(0.75*√(mass k))-1.1) (ht : 0 < t)
    (he : bell t ≤ L*(t*0.75)) :
    √(mass k)*(∫ a in y..u, bell (a*(0.75*√(mass k))-1.1)) ≤ L := by
  have hp : 0 < mass k := by linarith
  have hb := affine_tail (ht.trans_le hl) hy (by positivity)
  refine (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)).trans ?_
  have hn : 0 ≤ L := nonneg_of_mul_nonneg_left ((bell_pos t).le.trans he) (by positivity)
  have hx := ht.trans_le hl
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ((bell_anti ht.le hl).trans he) (sqrt_nonneg (mass k)),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ L*√(mass k) by positivity)]

lemma physical_six (hd : 350 ≤ mass k) (hq : odds k ≤ 6)
    (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) : Physical k 0.027 := by
  intro C f hc hf hb
  have hp : 0 < mass k := by linarith
  have hl : 308 ≤ mass k := by linarith
  have hs : 18.7 ≤ √(mass k) := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  let g := fun t => C*bell (t*(0.75*√(mass k))-1.1)
  have hg : Continuous g := by unfold g; fun_prop
  have hu : (0.4:ℝ) ≤ π/4 := by linarith only [pi_gt_three]
  have hv : π/4 ≤ 1.31 := by linarith only [pi_lt_d6]
  have hw : (1.31:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  have ha : back k 4.5 ≤ π/2 := (back_anti _ (by norm_num : (0:ℝ) ≤ 4.5)).trans_eq (back_base _)
  have h₁ : √(mass k)*(∫ t in (0.4:ℝ)..π/4, f t) ≤ C*0.00002 := by
    have he := integral_mono_on hu (sub_arc hf (by norm_num) hu (hv.trans hw))
      (hg.intervalIntegrable _ _) (fun t ht => by
        have hh : 5.08 ≤ t*(0.75*√(mass k)) := by
          linarith only [mul_le_mul ht.1 hs (by norm_num) (by linarith only [ht.1])]
        exact hb t ⟨ht.1,ht.2.trans (hv.trans hw)⟩ _ (by linarith) (.inl hh)
          (twos_floor hd hq hr (by linarith only [ht.1]) (ht.2.trans (hv.trans hw))
            (by linarith only [ht.1]) le_rfl (by linarith only [ht.2])))
    refine (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans ?_
    unfold g
    rw [integral_const_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hc
    apply twos_affine (t := 4.5) hd hu (by linarith only [hs]) (by norm_num)
    rw [show (4.5:ℝ) = micro 4500000 by norm_num [micro]]
    refine (bell_grid _).trans (le_trans (b := pico 41000000) ?_ (by norm_num [pico,micro]))
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (by decide +kernel : upperExp (4500000^2) ≤ 41000000)) (by norm_num)
  have h₂ : √(mass k)*(∫ t in π/4..1.31, f t) ≤ C*0.021 := by
    have he := integral_mono_on hv (sub_arc hf (by positivity) hv hw)
      ((by fun_prop : Continuous fun t => g (π/2-t)).intervalIntegrable _ _) (fun t ht => by
        have hh : 3.63 ≤ (π/2-t)*(0.75*√(mass k)) := by
          have hu' : 0.26 ≤ π/2-t := by linarith only [pi_gt_d4,ht.2]
          linarith only [mul_le_mul hu' hs (by norm_num) (by linarith only [hu'])]
        have hp' : 5.08 ≤ (π/2-t)*(0.75*√(mass k)) ∨ 0.94 ≤ t := by
          rcases le_total 0.94 t with hh|hh
          · exact .inr hh
          left
          have hu' : 0.56 ≤ π/2-t := by linarith only [pi_gt_three,hh]
          linarith only [mul_le_mul hu' hs (by norm_num) (by linarith only [hu'])]
        exact hb t ⟨hu.trans ht.1,ht.2.trans hw⟩ _ hh hp'
          (twos_floor hd hq hr (by linarith only [ht.1,pi_pos]) (ht.2.trans hw)
            (sub_nonneg.mpr (ht.2.trans hw)) (by linarith only [ht.1]) le_rfl))
    refine (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans ?_
    rw [integral_comp_sub_left g (π/2)]
    unfold g
    rw [integral_const_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hc
    have hu' : 0.26 ≤ π/2-1.31 := by linarith only [pi_gt_d4]
    apply twos_affine (t := 2.54) hd (by linarith only [hv])
      (by linarith only [mul_le_mul hu' hs (by norm_num) (by linarith only [hu'])]) (by norm_num)
    rw [show (2.54:ℝ) = micro 2540000 by norm_num [micro]]
    refine (bell_grid _).trans (le_trans (b := pico 39900000000) ?_ (by norm_num [pico,micro]))
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (by decide +kernel : upperExp (2540000^2) ≤ 39900000000)) (by norm_num)
  have h₃ := back_tail (L := 0.01227) hl hr hf hb hc (by norm_num) (E := 0.0276)
    (by
      rw [show (4.5:ℝ)*0.84-1.1 = micro 2680000 by norm_num [micro]]
      refine (bell_grid _).trans (le_trans (b := pico 27600000000) ?_ (by norm_num [pico]))
      exact div_le_div_of_nonneg_right (by exact_mod_cast
        (by decide +kernel : upperExp (2680000^2) ≤ 27600000000)) (by norm_num))
    (by norm_num)
  rw [← integral_add_adjacent_intervals (sub_arc hf (by norm_num) (by norm_num) hw)
    (sub_arc hf (by norm_num) (back_floor hl) ha),
    ← integral_add_adjacent_intervals (sub_arc hf (by norm_num) hu (hv.trans hw))
    (sub_arc hf (by positivity) hv hw)]
  linarith only [h₁,h₂,h₃,hc,mul_le_mul_of_nonneg_left high_area hc]

end
end Halfspace.Two.Test
