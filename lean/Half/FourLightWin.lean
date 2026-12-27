import Half.FourEvenTilt
import Half.FourOddWin
import Half.TwoRemaining

/-! # Four ones and arbitrary heavy count -/
namespace Halfspace.Two.FourEven
open Real Finset G Y
noncomputable section
variable {h : ℕ}

lemma compare (hh : 2 ≤ h) (he : Even h) :
    ∃ t : ℝ, (if h ≤ 4 then (0.6:ℝ) else 0.7) ≤ t ∧
      √((4*h+4+t^2)*(2/π)) < twoMean h 4 + t*(0.185*pn h) := by
  rw [(moments (by omega) he).1]
  rcases (show h=2 ∨ h=4 ∨ 6 ≤ h by obtain ⟨k,hk⟩ := he; omega) with h2|h4|h6
  · subst h
    refine ⟨0.6,by norm_num,?_⟩
    have hπ : 2/π ≤ (2:ℝ)/3.14159265 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20])
    rw [sqrt_lt' (by have := pn_pos 2; positivity)]
    norm_num [pn,Nat.choose]
    linarith
  · subst h
    refine ⟨0.6,by norm_num,?_⟩
    have hw := pn_wallis he hh
    rw [sqrt_lt' (by have := pn_pos 4; positivity)]
    norm_num [pn,Nat.choose] at hw ⊢
    linarith
  · refine ⟨0.7,by split <;> norm_num,?_⟩
    have hr : (6:ℝ) ≤ h := by exact_mod_cast h6
    have hp := pn_pos h
    rw [sqrt_lt' (by positivity)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pn_wallis he hh) (by positivity))
    rw [show (2*h+1.5)*pn h+0.7*(0.185*pn h) = (2*h+1.5+0.7*0.185)*pn h by ring,
      mul_pow,← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    field_simp
    nlinarith only [hr,sq_nonneg ((h:ℝ)-6)]

theorem wide (hh : 2 ≤ h) (he : Even h) : MixedAt h 4 (if h ≤ 4 then 0.6 else 0.7) := by
  obtain ⟨t,ht,hs⟩ := compare hh he
  let g := √(((h:ℝ)+1)/h)
  have hn : 0 < h := by omega
  have hg : 0 < g := by unfold g; positivity
  have hg' : g^2*h = h+1 := by
    unfold g
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have h4 : Even 4 := by decide
  have hp := pn_pos h
  have hp4 : pn 4 = 3/8 := by norm_num [pn,Nat.choose]
  apply Tilt.mixed_tilt (r := (if h ≤ 4 then (0.6:ℝ) else 0.7)) hn he h4 hg (by push_cast; linarith only [hg']) (μ := t)
    (Y := 0.185*pn h) (A := 0.1016*pn h) (B := pn h*pn 4/2) (l := 0) (b := 1)
  · exact ht
  · push_cast; exact hs
  · push_cast; exact safe hh he hg hg'
  · push_cast; exact lower hh he hg hg'
  · exact fun v u b hv hu hnorm => Tilt.common_half hn (by decide) he h4 v u b hv hu hnorm
  · rw [hp4]; positivity
  · norm_num
  · rw [hp4]; linarith
  · rw [hp4]; linarith
  · intro q V s _ _ _ ha hb; exact (hb.not_ge ha).elim

theorem win (hh : 2 ≤ h) (he : Even h) : MixedWin h 4 := by
  apply MixedAt.mono (wide hh he)
  split_ifs with h4
  · have hh4 : (h:ℝ) ≤ 4 := by exact_mod_cast h4
    push_cast
    rw [twoRadius,ite_eq_right (by linarith)]
  · exact twoRadius_le _

end
end Halfspace.Two.FourEven

namespace Halfspace.Two

theorem mixed_four_lights {h : ℕ} (hh : 2 ≤ h) : MixedWin h 4 := by
  rcases Nat.even_or_odd h with he|he
  · exact FourEven.win hh he
  · exact FourOdd.win (by obtain ⟨j,hj⟩ := he; omega) he

theorem two_of_six (win : ∀ h m : ℕ, 2 ≤ h → 6 ≤ m → Even m → MixedWin h m) :
    TwoWeights := by
  apply two_of_remaining
  intro h m hh hm he
  rcases hm.eq_or_lt with h4|h4
  · subst m; exact mixed_four_lights hh
  exact win h m hh (by obtain ⟨k,hk⟩ := he; omega) he

end Halfspace.Two
