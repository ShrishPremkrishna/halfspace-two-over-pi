import Half.SelCoverage
import Half.SelSmall

/-! # Lower bounds on the scaled centers in Region A -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}

structure Center (a : Fin n → ℝ) (k : Fin n → ℤ) (D L : ℝ) : Prop where
  parity : (∑ i, k i) % 2 = 0
  pos : 0 < score a k
  rad : radius a k ≤ L
  start : D-L ≤ score a k

lemma near_center {z T b D L : ℝ} (ha : dot a a = 1) (hz : z ∈ nearSet a T b D L)
    (hl : 0 ≤ L) (hd : L < D) :
    Center a (nearest a z) D L ∧ |z-score a (nearest a z)| ≤ L := by
  have h : (z-score a (nearest a z))^2 + radius a (nearest a z)^2 ≤ L^2 := by
    rw [radius_sq ha]
    exact (distSq_split ha z).symm.trans_le hz.2
  have hs : |z-score a (nearest a z)| ≤ L :=
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (radius a (nearest a z))]) hl
  have hd' : D-L ≤ score a (nearest a z) := by
    have : D < z := hz.1.1.1
    linarith [(abs_le.mp hs).2]
  exact ⟨⟨positive_even hz.1.2, (sub_pos.mpr hd).trans_le hd',
    le_of_sq_le_sq (by linarith [sq_nonneg (z-score a (nearest a z))]) hl, hd'⟩, hs⟩

lemma short_exclusion {b : ℝ} (ha : dot a a = 1) (he : beta a = b^2) (hb : 0 ≤ b)
    (hu : ∀ i, |a i| ≤ 0.20) (hn : ¬ Contact upperContacts a)
    (hp : (∑ i, k i) % 2 = 0) (hs : 4.85 ≤ score a k) (hr : radius a k ≤ 0.692) :
    2.8284 - 0.4*radius a k - radius a k^2/12.7 ≤ b*score a k := by
  have hpos : 0 < score a k := by linarith
  have hs' : 4.85^2 ≤ score a k^2 := pow_le_pow_left₀ (by norm_num) hs 2
  have hr' := pow_le_pow_left₀ (radius_nonneg a k) hr 2
  have hx : ¬ Listed upperContacts k 0.70 := by
    intro h
    apply hn
    refine contact_of_line hp (by norm_num) h hpos ?_
    rw [← score, ← radius_sq ha]
    have hh := radius_sq ha k
    have hm := mass_nonneg k
    linarith only [hs', hr', hh, hm, mul_le_mul_of_nonneg_right hr' hm]
  have hd : 162 ≤ mass k := le_of_not_gt (fun h => hx (short_listed ha hu hp hpos hr h))
  have ht : 12.7 ≤ score a k := by nlinarith [radius_sq ha k]
  have hR : 8 < ratio k := lt_of_not_ge fun h => hx (Or.inr (Or.inl ⟨hd,h,by norm_num⟩))
  have hq := hR.trans_le (ratio_upper ha he hb (by norm_num) hu hpos)
  have hr₀ := radius_nonneg a k
  have h₁ : 2.8284 ≤ b*score a k + 2*0.20*radius a k + radius a k^2/score a k := by
    apply le_of_sq_le_sq _ (by positivity)
    exact le_trans (by norm_num) hq.le
  linarith only [h₁, div_le_div_of_nonneg_left (sq_nonneg (radius a k)) (by norm_num) ht]

lemma center_large {D : ℝ} (ha : dot a a = 1) (hu : ∀ i, |a i| ≤ 0.20)
    (hd : 2.5 ≤ D) (hk : Center a k D 1.245) : 1/2 ≤ 0.20^2*mass k := by
  by_contra! h
  have hh := (gap_small ha (by norm_num : (0:ℝ) ≤ 0.20)
    (score_le (by norm_num) hu k) h.le hk.rad).2
  rw [abs_of_pos hk.pos] at hh
  linarith [hk.start]

theorem center_lower {b D : ℝ} (ha : dot a a = 1) (he : beta a = b^2)
    (hb : 0 ≤ b) (hb' : b ≤ 0.20) (hu : ∀ i, |a i| ≤ 0.20)
    (hn : ¬ Contact upperContacts a) (hd : 2.5 ≤ D) (hk : Center a k D 1.245) :
    0.90 ≤ b*score a k ∧ (radius a k ≤ 0.692 →
      2.8284 - 0.4*radius a k - radius a k^2/12.7 ≤ b*score a k) := by
  have hg {p q G : ℝ} := gap_large (p := p) (q := q) (G := G) ha he hb (by norm_num : (0:ℝ) < 0.20)
    (score_le (by norm_num) hu k) (center_large ha hu hd hk)
  constructor
  · rw [← abs_of_pos hk.pos]
    exact hg hk.rad (q := 0.933) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro hr
    have ht := hg hr (q := 0.98) (G := 0.970) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [abs_of_pos hk.pos] at ht
    exact short_exclusion ha he hb hu hn hk.parity
      (by linarith [mul_le_mul_of_nonneg_right hb' hk.pos.le]) hr

end
end Halfspace.Two.Sel
