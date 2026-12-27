import Half.SelProjection

/-! # The gap between integer centers

The parameter q is a lower bound on the fraction of mass parallel
to the ray in the large alternative. All tests are polynomial. -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k l : Fin n → ℤ}

lemma scaled_score {b q G : ℝ} (he : beta a = b^2) (hb : 0 ≤ b)
    (hm : 0 < mass k) (hq : 0 ≤ q) (hG : G^2 ≤ q^3)
    (hf : q*mass k ≤ score a k ^ 2) : G ≤ b*|score a k| := by
  have hh := pow_le_pow_left₀ (mul_nonneg hq hm.le) hf 3
  have hc := score_fourth a k
  rw [he] at hc
  apply le_of_sq_le_sq _ (mul_nonneg hb (abs_nonneg _))
  apply le_of_mul_le_mul_right _ (pow_pos hm 3)
  rw [mul_pow, sq_abs]
  calc
    _ ≤ (q*mass k)^3 := by rw [mul_pow]; gcongr
    _ ≤ _ := hh.trans (by linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (score a k))])

lemma gap_by_mass {b p m q G : ℝ} (ha : dot a a = 1) (he : beta a = b^2)
    (hb : 0 ≤ b) (hm : 0 < m) (hd : m ≤ mass k) (hr : radius a k ≤ p)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : p^2 ≤ (1-q)*m) (hG : G^2 ≤ q^3) :
    G ≤ b*|score a k| := by
  refine scaled_score he hb (hm.trans_le hd) hq hG ?_
  have hh := pow_le_pow_left₀ (radius_nonneg _ _) hr 2
  rw [radius_sq ha] at hh
  linarith only [hh, hp, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hq')]

lemma normalized_gap {t q : ℝ} (ht : 1/2 ≤ t) (_hq : 1/2 ≤ q)
    (hu : t*(1-t) ≤ q*(1-q)) : q ≤ t := by
  by_contra! hl
  have := mul_pos (sub_pos.mpr hl) (show 0 < t+q-1 by linarith)
  linarith

lemma gap_large {H b p q G : ℝ} (ha : dot a a = 1) (he : beta a = b^2) (hb : 0 ≤ b)
    (hH : 0 < H) (hs : |score a k| ≤ H*mass k) (hd : 1/2 ≤ H^2*mass k)
    (hr : radius a k ≤ p) (hq : 1/2 ≤ q) (hq' : q ≤ 1)
    (hp : H^2*p^2 ≤ q*(1-q)) (hG : G^2 ≤ q^3) : G ≤ b*|score a k| := by
  have h₁ := pow_le_pow_left₀ (radius_nonneg _ _) hr 2
  rw [radius_sq ha] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h₂
  have h₃ : mass k - H^2*mass k^2 ≤ p^2 := by linarith
  have hq₀ : q ≤ H^2*mass k := normalized_gap hd hq (by
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg H), hp])
  have hm := pos_of_mul_pos_right (show 0 < H^2*mass k by linarith) (sq_nonneg H)
  refine gap_by_mass ha he hb hm le_rfl hr (by linarith) hq' ?_ hG
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hH)
  linarith only [hp, mul_le_mul_of_nonneg_left hq₀ (sub_nonneg.mpr hq')]

lemma gap_small {H p : ℝ} (ha : dot a a = 1) (hH : 0 ≤ H)
    (hs : |score a k| ≤ H*mass k) (hd : H^2*mass k ≤ 1/2) (hr : radius a k ≤ p) :
    mass k ≤ 2*p^2 ∧ |score a k| ≤ 2*H*p^2 := by
  have h₁ := pow_le_pow_left₀ (radius_nonneg _ _) hr 2
  rw [radius_sq ha] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h₂
  have hh : mass k ≤ 2*p^2 := by
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hd (mass_nonneg k)]
  exact ⟨hh, hs.trans (by linarith only [mul_le_mul_of_nonneg_left hh hH])⟩

lemma gap_between {H b p q G : ℝ} (ha : dot a a = 1) (he : beta a = b^2) (hb : 0 ≤ b)
    (hH : 0 < H) (hu : ∀ i, |a i| ≤ H) (hd : 1/2 ≤ H^2*mass (k-l))
    (hr : radius a k + radius a l ≤ p) (hq : 1/2 ≤ q) (hq' : q ≤ 1)
    (hp : H^2*p^2 ≤ q*(1-q)) (hG : G^2 ≤ q^3) :
    G ≤ |b*score a k - b*score a l| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hb, ← score_sub]
  exact gap_large ha he hb hH (score_le hH.le hu _) hd ((radius_sub ha k l).trans hr) hq hq' hp hG

lemma small_between {H : ℝ} (ha : dot a a = 1)
    (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) (hd : H^2*mass (k-l) ≤ 1/2) :
    mass (k-l) ≤ 2*(radius a k + radius a l)^2 ∧
    |score a k - score a l| ≤ 2*H*(radius a k + radius a l)^2 := by
  rw [← score_sub]
  exact gap_small ha hH (score_le hH hu _) hd (radius_sub ha k l)

end
end Halfspace.Two.Sel
