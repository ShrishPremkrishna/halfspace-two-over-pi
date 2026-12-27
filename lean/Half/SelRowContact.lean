import Half.SelRowInput

/-! # Contact exclusions from the integer row tests -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}
  {H β : ℝ} {l r d low high j : ℕ}

lemma cap_real {c : ℕ} (hm : mass k = d) (hp : 0 < mass k)
    (hc : r^2*d*AA ≤ c^2*(d*AA-r^2)) :
    ((r:ℝ)/A)^2*mass k ≤ ((c:ℝ)/A)^2*(mass k-((r:ℝ)/A)^2) := by
  have ha := apos
  have hd : 0 < d := by rw [hm] at hp; exact_mod_cast hp
  have ht : r^2 ≤ d*AA := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le,mul_zero] at hc
    have hi : 0 < r^2 := by omega
    have he : 0 < AA := by decide
    exact (not_le.mpr (by positivity)) hc
  have hh := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht] at hh
  push_cast at hh
  rw [aa_sq] at hh
  rw [hm]
  field_simp
  linarith only [hh]

lemma cap_mono {R r c d : ℝ} (hr : 0 ≤ R) (hu : R ≤ r) (hd : 0 ≤ d)
    (hc : r^2*d ≤ c^2*(d-r^2)) : R^2*d ≤ c^2*(d-R^2) := by
  have h := pow_le_pow_left₀ hr hu 2
  exact (mul_le_mul_of_nonneg_right h hd).trans (hc.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h) (sq_nonneg _)))

namespace RowInput
variable (u : RowInput p a H β k l r d low high j)
include u

lemma no_flat (hj : j = 1) (hc : r^2*d*AA ≤ 714000^2*(d*AA-r^2)) : False := by
  have hf : flat k := by
    intro i
    have h := u.bound i
    rw [← Int.natCast_natAbs]
    omega
  have hh := cap_real u.mass_eq (mass_pos_of_score u.active.pos) hc
  rw [show ((714000:ℕ):ℝ)/A = 0.714 by norm_num [A]] at hh
  exact u.excluded (contact_cap u.norm.unit u.active.hit.parity u.active.pos (by norm_num)
    (Or.inl ⟨hf,le_rfl⟩) (cap_mono (radius_nonneg _ _) u.rad_hi (mass_nonneg _) hh))

lemma contact_test (hc : r^2*d*AA ≤ 700000^2*(d*AA-r^2)) :
    (8 < ratio k ∧ j ≠ 2) ∨ (j = 2 ∧ unlistedTwo p d r = true) ∨ j = 1 := by
  have hp := mass_pos_of_score u.active.pos
  have hh := cap_real u.mass_eq hp hc
  rw [show ((700000:ℕ):ℝ)/A = 0.70 by norm_num [A]] at hh
  have he := cap_mono (radius_nonneg _ _) u.rad_hi hp.le hh
  rcases ratio_or_exception u.norm u.active.nonneg u.active.hit.parity u.active.pos
    u.bounds.beta_hi u.excluded he with h|⟨h₀,hm,hb,hH,hl⟩
  · left
    refine ⟨h,fun hj => h.not_ge (two_ratio hp ?_)⟩
    exact fun i => (u.bound i).trans hj.le
  obtain ⟨i,_,hi⟩ := u.attained
  have hj : j ≤ 2 := by
    rw [vec_abs_eq u.active.nonneg] at hi
    exact (Nat.cast_injective (R := ℝ) hi).symm.trans_le (h₀ i)
  have hj' := u.max_pos
  by_cases hf : j = 1
  · exact Or.inr (Or.inr hf)
  right; left
  have hd : d = 32 := by exact_mod_cast u.mass_eq.symm.trans hm
  have hB : 313000 < p.B := by
    have h := hb.trans_le u.bounds.bhi
    norm_num [A] at h
    exact_mod_cast (show (313000:ℝ) < p.B by linarith)
  have hH' : 334000 < p.H := by
    have h := hH.trans_le u.bounds.hhi
    norm_num [A] at h
    exact_mod_cast (show (334000:ℝ) < p.H by linarith)
  have hr : r = 690000 := by
    rcases u.cut with h|h|h
    · exfalso
      apply u.excluded
      apply contact_cap u.norm.unit u.active.hit.parity u.active.pos (by norm_num) hl
      have h' : (r:ℝ) ≤ 680000 := by exact_mod_cast h
      have h₂ : radius a k ≤ 0.68 := u.rad_hi.trans (by norm_num [A]; linarith only [h'])
      exact cap_mono (radius_nonneg _ _) h₂ hp.le (by rw [hm]; norm_num)
    · exact h
    · have h' : (695000:ℝ) ≤ r := by exact_mod_cast h
      have h₂ : 0.695 ≤ (r:ℝ)/A := by norm_num [A]; linarith only [h']
      have h₃ := cap_mono (by norm_num : (0:ℝ) ≤ 0.695) h₂ hp.le hh
      rw [hm] at h₃
      norm_num at h₃
  exact ⟨by omega,by simp [unlistedTwo,hd,hr,hB,hH']⟩

lemma unlisted_pass {target : ℕ}
    (hr : 8 < ratio k) (h : unlistedCenter p l r d low ≥ target ∨
      unlistedCenter p l r d low > ceilQ (p.B*high) A) :
    (target:ℝ)/A ≤ β*score a k := by
  have ha := apos
  have h₁ := unlisted_center u.norm u.bounds u.mass_eq u.active.pos hr
    u.rad_lo u.rad_hi u.score_lo u.pos
  rcases h with h|h
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) ha.le).trans h₁
  have hh := mul_le_mul u.bounds.bhi u.score_hi u.active.pos.le (by positivity)
  have he := (h₁.trans hh)
  rw [div_mul_div_comm,← Nat.cast_mul,← div_div] at he
  have h₂ := (div_le_div_iff_of_pos_right ha).mp he
  exact ((not_le.mpr h) (Nat.cast_le.mp (h₂.trans (le_up _ _)))).elim

end RowInput
end
end Halfspace.Two.Sel.Middle
