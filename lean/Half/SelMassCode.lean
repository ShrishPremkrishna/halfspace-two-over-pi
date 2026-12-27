import Half.SelEntry

/-! # The row check for one mass and for all active masses -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}
  {H β : ℝ} {l r d target : ℕ}

lemma score_bracket (ha : Path.Normalized a H β) (hk : Active a H β k)
    (hm : mass k = d) (hl : (l:ℝ)/A ≤ radius a k) (hr : radius a k ≤ (r:ℝ)/A)
    (hu : r ≤ L) :
    0 < Nat.sqrt (d*AA-r^2) ∧
    (Nat.sqrt (d*AA-r^2):ℝ)/A ≤ score a k ∧
    score a k ≤ ((Nat.sqrt (d*AA-l^2)+1:ℕ):ℝ)/A := by
  have ha' := apos
  have hq : 4 ≤ d := by exact_mod_cast hk.mass_ge.trans_eq hm
  have h₁ : 1 ≤ d*AA-r^2 := by
    have h := Nat.mul_le_mul_right AA hq
    have h' := Nat.pow_le_pow_left hu 2
    unfold L at h'
    unfold AA at h ⊢
    omega
  have hd := radius_sq ha.unit k
  rw [hm] at hd
  have ht := hk.pos
  refine ⟨Nat.le_sqrt.mpr h₁,?_,?_⟩
  · rw [div_le_iff₀ ha']
    apply le_of_sq_le_sq _ (by positivity)
    refine (down_root _).trans ?_
    rw [Nat.cast_sub (by omega : r^2 ≤ d*AA),Nat.cast_mul,Nat.cast_pow,aa_sq]
    have h := pow_le_pow_left₀ (radius_nonneg a k) hr 2
    rw [div_pow,le_div_iff₀ (by positivity)] at h
    linarith only [h,congrArg (fun y => y*(A:ℝ)^2) hd]
  · rw [le_div_iff₀ ha',Nat.cast_add,Nat.cast_one]
    apply le_of_sq_le_sq _ (by positivity)
    refine le_trans ?_ (up_root _).le
    rw [cast_cut,Nat.cast_mul,Nat.cast_pow,aa_sq]
    apply le_max_of_le_left
    have h := pow_le_pow_left₀ (by positivity) hl 2
    rw [div_pow,div_le_iff₀ (by positivity)] at h
    linarith only [h,congrArg (fun y => y*(A:ℝ)^2) hd]

lemma center_mass (ha : Path.Normalized a H β) (hd : Bounds p H β) (hk : Active a H β k)
    (hn : ¬ Contact upperContacts a) (hm : mass k = d) (hd' : d ≤ 7000)
    (hl : (l:ℝ)/A ≤ radius a k) (hr : radius a k ≤ (r:ℝ)/A)
    (hu : r ≤ L) (ht : RowCut r) (hc : centerMass p l r target d = true) :
    (target:ℝ)/A ≤ β*score a k := by
  obtain ⟨h₀,h₁,h₂⟩ := score_bracket ha hk hm hl hr hu
  have h₃ := projection_bound ha hd hm
  rw [abs_of_pos hk.pos] at h₃
  have h₄ := Nat.cast_le.mp ((div_le_div_iff_of_pos_right apos).mp (h₁.trans h₃))
  unfold centerMass at hc
  dsimp only at hc
  split at hc
  next h =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    exact center_mul h₁ ((div_le_iff₀ apos).mp hd.blo) (h.resolve_right (not_lt.mpr h₄))
  obtain ⟨j,hj,hj',hi,hb⟩ := head_witness ha hk hm hd'
  have u : RowInput p a H β k l r d (Nat.sqrt (d*AA-r^2)) (Nat.sqrt (d*AA-l^2)+1) j :=
    ⟨ha,hd,hk,hm,hl,hr,h₁,h₂,h₀,hj,hj',hi,hb,ht,hn⟩
  obtain ⟨hmn,hmx⟩ := u.max_range
  let j₀ := max 1 ((p.h*Nat.sqrt (d*AA-r^2)-r*A)/AA)
  have h := (allN_iff _ _).mp hc (j-j₀) (by unfold j₀; omega)
  rw [Nat.add_sub_of_le hmn] at h
  exact u.center_entry h

lemma active_cutoff (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hk : Active a H β k) (hm : mass k = d) :
    d ≤ if p.b < 160000 then 7000 else 400 := by
  have h₁ : β*score a k < 3.15 := by linarith only [hk.stop,hd.beta_hi]
  have h₂ := radius_sq ha.unit k
  have h₃ := pow_le_pow_left₀ (radius_nonneg a k) hk.rad.le 2
  have hb := hd.blo
  norm_num [A] at hb
  split
  · have h₄ : (40000:ℝ) ≤ p.b := by exact_mod_cast hd.bmin
    have hh : 0.04 ≤ β := by linarith
    have ht : score a k ≤ 79 := by
      linarith only [h₁,mul_le_mul_of_nonneg_right hh hk.pos.le]
    exact_mod_cast (show (d:ℝ) ≤ 7000 by
      linarith only [hm,h₂,h₃,pow_le_pow_left₀ hk.pos.le ht 2])
  next h =>
    have h₄ : (160000:ℝ) ≤ p.b := by exact_mod_cast le_of_not_gt h
    have hh : 0.16 ≤ β := by linarith
    have ht : score a k ≤ 19.7 := by
      linarith only [h₁,mul_le_mul_of_nonneg_right hh hk.pos.le]
    exact_mod_cast (show (d:ℝ) ≤ 400 by
      linarith only [hm,h₂,h₃,pow_le_pow_left₀ hk.pos.le ht 2])

lemma target_cutoff (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hk : Active a H β k) (hm : mass k = d) (hr : radius a k ≤ (r:ℝ)/A)
    (h : β*score a k < (target:ℝ)/A) :
    d ≤ ceilQ (target^2*AA+r^2*p.b^2) (AA*p.b^2) := by
  have ha' := apos
  have hb : 0 < (p.b:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hd.bmin
  have hh := (mul_le_mul_of_nonneg_right hd.blo hk.pos.le).trans h.le
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right ha'] at hh
  have he := radius_sq ha.unit k
  rw [hm] at he
  have h₁ := pow_le_pow_left₀ (radius_nonneg a k) hr 2
  rw [div_pow,le_div_iff₀ (by positivity)] at h₁
  have h₂ := pow_le_pow_left₀ (mul_nonneg hb.le hk.pos.le) hh 2
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (le_up _ _)
  push_cast
  rw [aa_sq,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (p.b:ℝ)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (A:ℝ)),
    congrArg (fun y => y*(A:ℝ)^2*(p.b:ℝ)^2) he]

theorem center_ok (ha : Path.Normalized a H β) (hd : Bounds p H β) (hk : Active a H β k)
    (hn : ¬ Contact upperContacts a) (hl : (l:ℝ)/A ≤ radius a k)
    (hr : radius a k ≤ (r:ℝ)/A) (hu : r ≤ L) (ht : RowCut r)
    (hc : centerOK p l r target = true) : (target:ℝ)/A ≤ β*score a k := by
  by_contra! h
  obtain ⟨m,hm⟩ := mass_even hk.hit.parity
  have hm' : mass k = ((2*m:ℕ):ℝ) := by push_cast; exact hm
  have hm₀ : 4 ≤ 2*m := by exact_mod_cast hk.mass_ge.trans_eq hm'
  have h₁ := active_cutoff ha hd hk hm'
  have h₂ := target_cutoff ha hd hk hm' hr h
  have h₃ : 2*m ≤ 7000 := h₁.trans (by split <;> decide)
  have hc' := (allN_iff _ _).mp hc (m-2) (by omega)
  rw [show 2*(m-2)+4 = 2*m by omega] at hc'
  exact h.not_ge (center_mass ha hd hk hn hm' h₃ hl hr hu ht hc')

end
end Halfspace.Two.Sel.Middle
