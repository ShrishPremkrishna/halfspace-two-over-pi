import Half.SelTwoProjection

/-! # Seven exceptional profiles, six impossible below .33

The same two-slope fourth-moment inequality is used for all seven.
Constants are only witnesses to the displayed polynomial inequalities. -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {H β : ℝ}

lemma profile_test (ha : Path.Normalized a H β) (hk : 0 ≤ k)
    (hu : ∀ i, (k i).natAbs ≤ 2) (hp : 0 < score a k) (hr : radius a k ≤ 0.70)
    {u b : ℕ} (hu' : multiplicity k 1 = u) (hb : multiplicity k 2 = b)
    (s w p q bound : ℝ) (hw : 0 ≤ w) (hw' : (u:ℝ)*b ≤ w^2)
    (hs : s^2+0.70^2 ≤ (u:ℝ)+4*b) (hp' : 0 ≤ p) (hq : 2*p^3 ≤ q^3)
    (hd : 0 < (u:ℝ)+4*b)
    (ht : bound^2 < 4*(p^3*s+(q^3-2*p^3)*((2*b*s-w*0.70)/(u+4*b))) -
      3*(u*p^4+b*q^4)) :
    bound < β ∧ (2*b*s-w*0.70)/(u+4*b) ≤ H*b := by
  have hm := two_mass hu
  rw [hu',hb] at hm
  have h₁ : s ≤ score a k := by
    apply le_of_sq_le_sq _ hp.le
    linarith only [hs,radius_sq ha.unit k,hm,pow_le_pow_left₀ (radius_nonneg a k) hr 2]
  have h₂ := twos_lower ha hk hu (mass_pos_of_score hp) hw hr h₁ (by rw [hu',hb]; exact hw')
  rw [hb,hm] at h₂
  have h₃ := twos_line ha hk hu p q
  rw [hu',hb] at h₃
  have h₄ := twos_upper ha k
  rw [hb] at h₄
  have h₅ := (div_le_iff₀ hd).mpr (h₂.trans_eq (mul_comm _ _))
  refine ⟨?_,h₅.trans h₄⟩
  have h₆ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hp' 3)
  have h₇ := mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hq)
  by_contra! hh
  linarith only [pow_le_pow_left₀ ha.positive.le hh 2,ht,h₃,h₆,h₇]

theorem only_exception (ha : Path.Normalized a H β) (hk : 0 ≤ k)
    (hu : ∀ i, (k i).natAbs ≤ 2) (hp : 0 < score a k) (hr : radius a k ≤ 0.70)
    (hb : β ≤ 0.33) (hcap : capTwo (multiplicity k 1) (multiplicity k 2) < 700) :
    multiplicity k 1 = 4 ∧ multiplicity k 2 = 7 ∧ 0.313 < β ∧ 0.334 < H := by
  unfold capTwo at hcap
  split at hcap
  next h =>
    have hh := profile_test ha hk hu hp hr h.1 h.2 5.6133 5.2916 0.233 0.335 0.313
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    refine ⟨h.1,h.2,hh.1,?_⟩
    have h' := hh.2
    norm_num at h'
    linarith
  split at hcap
  next h =>
    exfalso
    rcases h with ⟨h₂,h₁|h₁|h₁⟩ | ⟨h₂,h₁|h₁⟩ | ⟨h₂,h₁⟩
    · exact hb.not_gt (profile_test ha hk hu hp hr h₁ h₂ 2.7404 2 0.42 0.53 0.33
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
    · exact hb.not_gt (profile_test ha hk hu hp hr h₁ h₂ 3.0838 2.4495 0.361 0.457 0.33
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
    · exact hb.not_gt (profile_test ha hk hu hp hr h₁ h₂ 3.3926 2.8285 0.322 0.407 0.33
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
    · exact hb.not_gt (profile_test ha hk hu hp hr h₁ h₂ 3.6755 3.4642 0.32 0.439 0.33
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
    · exact hb.not_gt (profile_test ha hk hu hp hr h₁ h₂ 3.9382 4 0.289 0.405 0.33
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
    · exact hb.not_gt (profile_test ha hk hu hp hr h₁ h₂ 4.8487 4.4722 0.267 0.378 0.33
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
  omega

lemma contact_cap (ha : dot a a = 1) (he : (∑ i, k i) % 2 = 0)
    (hp : 0 < score a k) {r : ℝ} (hr : 0 ≤ r) (hl : Listed upperContacts k r)
    (hc : radius a k^2 * mass k ≤ r^2 * (mass k - radius a k^2)) :
    Contact upperContacts a := by
  refine contact_of_line he hr hl hp ?_
  rw [← score,← radius_sq ha]
  linarith only [hc]

lemma ratio_or_exception (ha : Path.Normalized a H β) (hk : 0 ≤ k)
    (he : (∑ i, k i) % 2 = 0) (hp : 0 < score a k) (hb : β ≤ 0.33)
    (hn : ¬ Contact upperContacts a)
    (hc : radius a k^2 * mass k ≤ 0.70^2 * (mass k - radius a k^2)) :
    8 < ratio k ∨ ((∀ i, (k i).natAbs ≤ 2) ∧ mass k = 32 ∧ 0.313 < β ∧ 0.334 < H ∧
      Listed upperContacts k 0.690) := by
  by_cases hr : 8 < ratio k
  · exact Or.inl hr
  have hm := mass_pos_of_score hp
  rcases listed_or_two he hm (le_of_not_gt hr) with hl|⟨hu,ht,hl⟩
  · exact (hn (contact_cap ha.unit he hp (by norm_num) hl hc)).elim
  have hr' : radius a k ≤ 0.70 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_right _ hm
    linarith only [hc,sq_nonneg (radius a k)]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := only_exception ha hk hu hp hr' hb ht
  rw [h₁,h₂,show (capTwo 4 7:ℝ)/1000 = 0.690 by norm_num [capTwo]] at hl
  exact Or.inr ⟨hu,by rw [two_mass hu,h₁,h₂]; norm_num,h₃,h₄,hl⟩

end
end Halfspace.Two.Sel.Middle
