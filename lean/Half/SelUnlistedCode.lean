import Half.SelUnlisted

/-! # The center test on the unlisted branch -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}
  {H β : ℝ} {l r d low : ℕ}

lemma expanded_bound (ha : Path.Normalized a H β) (hp : 0 < score a k) :
    let t := score a k
    let R := radius a k
    (∑ i, vec k i^4)/t^2 ≤ (β*t)^2 + 2*(2*√(H^2-β^2)*R)*(β*t) +
      (6*H^2*R^2 + 4*H*R^3/t + R^4/t^2) := by
  refine (div_le_div_of_nonneg_right (expand_fourth ha hp) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

lemma triangle_code {R t u : ℝ} (hd : Bounds p H β) (_hh : 0 ≤ H)
    (hr : R ≤ r/A) (hr' : 0 ≤ R) (ht : (low:ℝ)/A ≤ t) (hl : 0 < low)
    (hu : 0 ≤ u) (h : 2.828427 ≤ u + 2*H*R + R^2/t) :
    ((2828427-ceilQ (2*p.H*r) A-ceilQ (r*r) low:ℕ):ℝ)/A ≤ u := by
  have ha := apos
  have h₁ : 2*H*R ≤ (ceilQ (2*p.H*r) A:ℝ)/A := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) ha.le)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hp := hd.hhi
    exact le_trans (b := 2*((p.H:ℝ)/A)*(r/A)) (by gcongr) (le_of_eq (by ring))
  have h₂ : R^2/t ≤ (ceilQ (r*r) low:ℝ)/A := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) ha.le)
    rw [Nat.cast_mul]
    refine le_trans (b := ((r:ℝ)/A)^2/(low/A)) (by gcongr) (le_of_eq ?_)
    field_simp
  rw [cast_cut,cast_cut,Nat.cast_ofNat,← max_div_div_right ha.le,zero_div,sub_div,
    ← max_div_div_right ha.le,zero_div,sub_div]
  refine max_le (sub_le_iff_le_add.mpr (max_le ?_ (by positivity))) hu
  rw [show (2828427:ℝ)/A = 2.828427 by norm_num [A]]
  linarith only [h,h₁,h₂]

theorem unlisted_center (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hm : mass k = d) (hp : 0 < score a k) (hR : 8 < ratio k)
    (hl : (l:ℝ)/A ≤ radius a k) (hr : radius a k ≤ r/A)
    (ht : (low:ℝ)/A ≤ score a k) (hlow : 0 < low) :
    (unlistedCenter p l r d low:ℝ)/A ≤ β*score a k := by
  have ha' := apos
  have hb := ha.positive
  have hh := hb.trans_le ha.bounds.2
  have hr' := radius_nonneg a k
  have h₁ := fourth_integral hm (mass_pos_of_score hp) hR
  have h₂ := w_code hd hb ha.bounds.2 hr hr'
  have h₃ := loss_code_upper hd hh.le hr hr' ht hlow
  have h₄ := base_code hl hp ((radius_sq ha.unit k).trans (by rw [hm]))
  unfold unlistedCenter
  rw [Nat.cast_max,← max_div_div_right ha'.le]
  apply max_le
  · apply root_sub (by positivity)
    refine h₄.trans ((div_le_div_of_nonneg_right h₁ (sq_nonneg _)).trans
      ((expanded_bound ha hp).trans (add_le_add (add_le_add le_rfl ?_) h₃)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (by positivity)
  · have hq := ratio_upper ha.unit ha.moment hb.le hh.le
      (fun i => (abs_of_nonneg (ha.nonneg i)).trans_le (ha.top i)) hp
    apply triangle_code hd hh.le hr hr' ht hlow (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    exact (by norm_num : (2.828427:ℝ)^2 ≤ 8).trans (hR.le.trans hq)

end
end Halfspace.Two.Sel.Middle
