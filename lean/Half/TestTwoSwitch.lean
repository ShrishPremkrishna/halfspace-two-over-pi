import Half.TestTwoLift

/-! # The .85 switch after removing the null direction -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b v : Fin n → ℝ} {R B : ℝ}

lemma slope_ties (k : Fin n → ℤ) (u : Fin n → ℝ) :
    G.slope (vec k) u = drift k u + ties k (fun x => |lin u x|) := by
  unfold G.slope drift ties
  simp only [mul_ite,mul_one,mul_zero]

lemma OddPair.switch (a : OddPair k b) (h : SparseData k R 800 2)
    (hd : ∀ u, dot (vec k) u = 0 → dot u u = 1 →
      -B ≤ bracket k (driftIntegrand k u))
    (hm : 0.61225+0.85/(0.725*1.3)*(1.06*0.481)+0.85*B <
      bracket k (combined k (0.85/(0.725*1.3)))) : Stable k 0.70 := by
  let Y := ((normFactor k*prob k-1.06*0.481)/(0.725*1.3)-B)/normFactor k
  have hn : 0 < length k b := by linarith only [a.length_min h]
  have hp := norm_pos h.pos
  have he : √((mass k+0.85^2)*(2/π)) < F (vec k)+0.85*Y := by
    apply lt_of_mul_lt_mul_left _ hp.le
    refine (target_upper h.pos _).trans_lt ?_
    have hc := combined_lower (by linarith only [h.large] : 162 ≤ mass k)
      h.even (0.85/(0.725*1.3))
    unfold Y
    rw [mul_add,mul_left_comm (normFactor k),mul_div_cancel₀ _ hp.ne']
    rw [show (0.725:ℝ)*1.3 = 377/400 by norm_num,div_div_eq_mul_div] at hc hm ⊢
    linarith only [hc,hm]
  have hy (u : Fin n → ℝ) (hu : dot u u = 1) (ho : dot (vec k) u = 0)
      (hb : dot (direction k b) u = 0) : Y ≤ G.slope (vec k) u := by
    have hh := hd u ho hu
    rw [(drift_inversion h.even u).normalize] at hh
    have ht := a.lift h ho hu hb
    unfold Y
    rw [slope_ties,div_le_iff₀ hp]
    rw [show (0.725:ℝ)*1.3 = 377/400 by norm_num,div_div_eq_mul_div]
    linarith only [ht,hh]
  intro w ho hw hf
  have hw' : w ≠ 0 := by
    intro hz
    obtain ⟨x,hx⟩ := a.tie
    rw [hz,add_zero] at hf
    exact hf x hx
  have hu : √(dot w w) • hat w = w := by
    rw [hat,smul_smul,mul_inv_cancel₀ (hat_pos hw').ne',one_smul]
  have ha : dot (vec k) (hat w) = 0 := by rw [hat,dot_smul_right,ho,mul_zero]
  have hs : √(dot w w) ≤ 0.70 := sqrt_le_iff.mpr ⟨by norm_num,hw⟩
  have ht := null_switch (H := vec k) (N := direction k b) (ρ := 0.64) (t := 0.85)
    (by rw [direction_unit hn]; norm_num) (direction_perp h.pos b) a.tie
    (by norm_num) (by norm_num) (by norm_num) (a.switch_bound h) hy he
    (hat w) (√(dot w w)) (hat_self hw') ha (hat_pos hw') (by linarith only [hs]) (by rwa [hu])
  rwa [hu] at ht

end
end Halfspace.Two.Test
