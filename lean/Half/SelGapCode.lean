import Half.SelVerified

/-! # Mass pruning and lower bounds for gaps in the two center scales -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}
  {H β : ℝ} {m M P : ℕ}

lemma least_bounds (p : Param) (P fuel m M : ℕ) (he : m%2 = M%2) (h : m ≤ M)
    (hh : M*AA ≤ projection p M ^ 2+P*P) :
    m ≤ leastMass p P fuel m ∧ leastMass p P fuel m ≤ M := by
  induction fuel generalizing m with
  | zero => exact ⟨le_rfl,h⟩
  | succ fuel ih =>
    rw [leastMass]
    split
    · exact ⟨le_rfl,h⟩
    next h' =>
      have hn : m ≠ M := fun e => h' (by rw [e,pow_two P]; exact hh)
      obtain ⟨hl,hu⟩ := ih (m+2) (by omega) (by omega)
      exact ⟨(by omega : m ≤ m+2).trans hl,hu⟩

lemma least_feasible (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hm : mass k = (M:ℝ)) (hr : radius a k ≤ P/A) :
    M*AA ≤ projection p M ^ 2+P*P := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (projection_bound ha hd hm) 2
  have h' := pow_le_pow_left₀ (radius_nonneg a k) hr 2
  have he := radius_sq ha.unit k
  rw [sq_abs,div_pow,le_div_iff₀ (sq_pos_of_pos apos)] at h
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos apos)] at h'
  rw [hm] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  rw [aa_sq]
  linarith only [h,h',congrArg (fun x => x*(A:ℝ)^2) he]

lemma unscaled_gap (ha : Path.Normalized a H β)
    (hm : (m:ℝ) ≤ mass k) (ht : 0 ≤ score a k) (hr : radius a k ≤ P/A) :
    (Nat.sqrt (m*AA-P*P):ℝ)/A ≤ score a k := by
  have h := pow_le_pow_left₀ (radius_nonneg a k) hr 2
  rw [radius_sq ha.unit,div_pow,le_div_iff₀ (sq_pos_of_pos apos)] at h
  rw [div_le_iff₀ apos]
  apply le_of_sq_le_sq _ (mul_nonneg ht apos.le)
  refine (down_root _).trans (cut_le _ _ (sq_nonneg _) ?_)
  rw [Nat.cast_mul,Nat.cast_mul,aa_sq]
  linarith only [h,mul_le_mul_of_nonneg_right hm (sq_nonneg (A:ℝ))]

lemma gap_cube (v : ℕ) :
    ((Nat.sqrt (v*v/AA*v/AA):ℝ)/A)^2 ≤ ((v:ℝ)/AA)^3 := by
  have he := aapos
  rw [div_pow,← aa_sq]
  refine (div_le_div_of_nonneg_right (down_root _) he.le).trans ?_
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans ?_
  rw [Nat.cast_mul]
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (down_le _ _) (by positivity)) he.le) he.le) (le_of_eq ?_)
  rw [Nat.cast_mul]
  ring

lemma gap_code (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hm : (m:ℝ) ≤ mass k) (hm' : 0 < m)
    (ht : 0 ≤ score a k) (hr : radius a k ≤ P/A) :
    (gapAt p P m:ℝ)/A ≤ β*score a k := by
  let x := m*AA-P*P
  let v := x/m
  have hp := ha.positive
  have hA := apos
  have he := aapos
  unfold gapAt
  rw [Nat.cast_max,← max_div_div_right hA.le]
  apply max_le
  · refine (div_le_div_of_nonneg_right (down_le _ _) hA.le).trans ?_
    rw [Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul hd.blo (unscaled_gap ha hm ht hr)
      (by positivity) hp.le)
    ring
  by_cases h : P*P ≤ m*AA
  · have h₀ : 0 < (m:ℝ) := by positivity
    have hv : v*m ≤ m*AA-P*P := Nat.div_mul_le_self _ _
    have h₁ := Nat.cast_le (α := ℝ) |>.mpr hv
    rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at h₁
    have h₂ : (v:ℝ)/AA ≤ 1 := by
      rw [div_le_one he]
      apply le_of_mul_le_mul_right _ h₀
      linarith only [h₁,sq_nonneg (P:ℝ)]
    rw [← abs_of_nonneg ht]
    refine gap_by_mass ha.unit ha.moment hp.le h₀ hm hr
      (by positivity : 0 ≤ (v:ℝ)/AA) h₂ ?_ (gap_cube v)
    rw [div_pow,← aa_sq]
    field_simp
    linarith only [h₁]
  · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.zero_div,zero_mul,Nat.sqrt_zero,
      Nat.cast_zero,zero_div]
    exact mul_nonneg hp.le ht

lemma short_gap (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hm : mass k = (m:ℝ)) (hm' : 0 < m) {y : ℕ} (hy : (y:ℝ)/A ≤ score a k) :
    ((max (p.b*y/A) (y^3/(m*(Nat.sqrt (m*AA)+1)*A)):ℕ):ℝ)/A ≤ β*score a k := by
  have hA := apos
  have hp := ha.positive
  have h₀ : 0 < (m:ℝ) := by positivity
  have hs := (by positivity : 0 ≤ (y:ℝ)/A).trans hy
  rw [Nat.cast_max,← max_div_div_right hA.le]
  apply max_le
  · refine (div_le_div_of_nonneg_right (down_le _ _) hA.le).trans ?_
    rw [Nat.cast_mul]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul hd.blo hy (by positivity) hp.le)
  have hr := up_root (m*AA)
  rw [Nat.cast_mul,aa_sq] at hr
  have he : 0 < mass k := hm.symm ▸ h₀
  rw [← abs_of_nonneg hs]
  refine (div_le_div_of_nonneg_right (down_le _ _) hA.le).trans
    (scaled_score ha.moment hp.le he (by positivity : 0 ≤ ((y:ℝ)/A)^2/m) ?_ ?_)
  · push_cast
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hr.le (pow_nonneg (Nat.cast_nonneg (α := ℝ) y) 6)]
  · rw [hm,div_mul_cancel₀ _ h₀.ne']
    exact pow_le_pow_left₀ (by positivity) hy 2

end
end Halfspace.Two.Sel.Middle
