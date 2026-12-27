import Half.SelException
import Half.BoxScalar

/-! # Every active middle cell has even mass at least four -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section

lemma floor_lower_code : (floorLower:ℝ)/Q ≤ dropCost (1.06^2) := by
  have he := epos
  have hd := dpos
  have hq := qpos
  unfold floorLower
  refine (div_le_div_of_nonneg_right (down_le _ _) hq.le).trans ?_
  rw [Nat.cast_mul,mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
  refine (expo_lower _).trans (exp_le_exp.mpr ?_)
  rw [neg_mul,neg_le_neg_iff]
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ pi_pos.le pi_bounds.2 2) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_up _ _) he.le)
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,L,AA]
  field_simp
  ring

lemma gauss_code (s : ℕ) : dropCost (s/AA) ≤ (gauss s:ℝ)/Q := by
  have he := epos
  have hd := dpos
  have hq := qpos
  have hp := pil_pos
  have ha : 0 < (AA:ℝ) := by norm_num [AA]
  unfold gauss
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) hq.le)
  rw [Nat.cast_mul,mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
  refine le_trans (exp_le_exp.mpr ?_) (expo_upper _)
  rw [neg_mul,neg_le_neg_iff]
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) pi_bounds.1 2)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  push_cast
  field_simp

lemma two_gap_test : gauss 1037639000000 * (gUp 3700)^2 ≤ floorLower * Q^2 := by
  decide +kernel

lemma two_gap : dropCost 1.037639*((gUp 3700:ℝ)/Q)^2 ≤ dropCost (1.06^2) := by
  have hq := qpos
  have h : (gauss 1037639000000:ℝ)*(gUp 3700:ℝ)^2 ≤ (floorLower:ℝ)*Q^2 :=
    by exact_mod_cast two_gap_test
  have hg := gauss_code 1037639000000
  rw [show ((1037639000000:ℕ):ℝ)/AA = 1.037639 by norm_num [AA]] at hg
  refine (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans (le_trans ?_ floor_lower_code)
  field_simp
  rw [mul_comm _ (floorLower:ℝ)]; exact h

variable {n : ℕ} {a : Fin n → ℝ} {H β x : ℝ} {k : Fin n → ℤ}

lemma no_mass_two (ha : Path.Normalized a H β) (hb : β ≤ 0.33)
    (hx : x ∈ excessSet a 2.8 β (1/(2*H)) 1.06) : mass (nearest a x) ≠ 2 := by
  intro hm
  have hp := (excess_near hx).1.2
  have ht : distSq a x ≤ 1.06^2 := (excess_near hx).2
  have he : distSq a x = (x-score a (nearest a x))^2 + (2-score a (nearest a x)^2) := by
    rw [distSq_split ha.unit,hm]; rfl
  have h₁ := score_fourth a (nearest a x)
  rw [hm,ha.moment] at h₁
  have hs : score a (nearest a x)^2 ≤ 0.981^2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← pow_mul]
    linarith only [h₁,pow_le_pow_left₀ ha.positive.le hb 2]
  have hd : 1.037639 ≤ distSq a x := by
    linarith only [he,hs,sq_nonneg (x-score a (nearest a x))]
  have hs' := le_of_sq_le_sq hs (by norm_num)
  have hh : x ≤ 1.275 := by
    have h : x-score a (nearest a x) ≤ 0.294 :=
      le_of_sq_le_sq (by linarith only [ht,he,hs]) (by norm_num)
    linarith only [h,hs']
  have hh' := ha.positive.trans_le ha.bounds.2
  have hx' := (by positivity : 0 < 1/(2*H)).trans hx.1.1
  have hi : ((3700:ℕ):ℝ)/10000 ≤ |dot (miss a x) (vec (nearest a x))/mass (nearest a x)| := by
    rw [miss,dot_sub_left,dot_smul_left,← mass,hm,← score]
    refine le_trans ?_ (neg_le_abs _)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hs' hx'.le,hh]
  have hc := projected_code hp (by linarith only [hm])
    (show mass (nearest a x) = ((2:ℕ):ℝ) by simpa using hm) hi
  exact hx.2.not_ge (hc.trans ((mul_le_mul_of_nonneg_right (drop_anti hd) (sq_nonneg _)).trans two_gap))

structure Active (a : Fin n → ℝ) (H β : ℝ) (k : Fin n → ℤ) : Prop where
  hit : Path.Hit a 2.8 β (1/(2*H)) 1.06 k
  pos : 0 < score a k
  nonneg : 0 ≤ k
  sorted : Antitone k
  mass_ge : 4 ≤ mass k
  rad : radius a k < 1.06
  stop : β*score a k < 2.8+β*1.06

lemma active_of_hit (ha : Path.Normalized a H β) (hb : β ≤ 0.33)
    (hh : Path.Hit a 2.8 β (1/(2*H)) 1.06 k) : Active a H β k := by
  obtain ⟨z,hz,rfl⟩ := hh
  have hp := ha.positive
  have ht := hp.trans_le ha.bounds.2
  have hx : 1/(2*H) < z := hz.1.1
  have hx' := (by positivity : 0 < 1/(2*H)).trans hx
  obtain ⟨hd,hm,hq⟩ := floor_mass ha hx (excess_near hz).1.2
  have ho : 0 < score a (nearest a z) := pos_of_mul_pos_right
    (lt_trans (by linarith only [hd] : 0 < mass (nearest a z)) hq) (by positivity)
  have hdist : distSq a z < 1.06^2 := by
    by_contra! h
    exact hz.2.not_ge ((le_abs_self _).trans ((gaussian _ _).trans (drop_anti h)))
  rw [distSq_split ha.unit,← score,← radius_sq ha.unit] at hdist
  have hr : radius a (nearest a z) < 1.06 := by
    nlinarith only [hdist,sq_nonneg (z-score a (nearest a z)),radius_nonneg a (nearest a z)]
  have hs : score a (nearest a z)-z ≤ 1.06 :=
    le_of_sq_le_sq (by rw [sub_sq_comm]; linarith only [hdist,sq_nonneg (radius a (nearest a z))])
      (by norm_num)
  have hu : β*z < 2.8 := hz.1.2
  exact ⟨⟨z,hz,rfl⟩,ho,nearest_nonneg ha.nonneg hx'.le,nearest_sorted ha.sorted hx'.le,
    hm.resolve_left (no_mass_two ha hb hz),hr,by
      linarith only [hu,mul_le_mul_of_nonneg_left hs hp.le]⟩

end
end Halfspace.Two.Sel.Middle
