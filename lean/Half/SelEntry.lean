import Half.SelRowContact

/-! # Every successful entry test covers the actual maximum -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}
  {H β : ℝ} {l r d low high j target : ℕ}

lemma center_mul {v : ℕ} {t : ℝ} (hl : (low:ℝ)/A ≤ t) (hv : (v:ℝ) ≤ β*A)
    (h : low*v ≥ target*A) :
    (target:ℝ)/A ≤ β*t := by
  have ha := apos
  have h' : (target:ℝ)*A ≤ low*(v:ℝ) := by exact_mod_cast h
  have h₁ := (div_le_iff₀ ha).mp hl
  have h₂ := mul_le_mul h₁ hv (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h₁)
  rw [div_le_iff₀ ha]
  apply le_of_mul_le_mul_right _ ha
  linarith only [h',h₂]

lemma coordinate_mass (k : Fin n → ℤ) (i : Fin n) : vec k i^2 ≤ mass k := by
  rw [mass,dot_self_eq]
  exact single_le_sum (f := fun j => vec k j^2) (fun _ _ => sq_nonneg _) (mem_univ i)

namespace RowInput
variable (u : RowInput p a H β k l r d low high j)
include u

theorem center_entry (hc : centerEntry p l r d low high target j = true) :
    (target:ℝ)/A ≤ β*score a k := by
  obtain ⟨i,hi,hj⟩ := u.attained
  obtain ⟨h₁,h₂⟩ := fourth_pass u.norm u.bounds
    (bFourth_le u.norm u.bounds u.mass_eq i hi hj u.j_le u.score_lo)
  unfold centerEntry at hc
  dsimp only at hc
  rw [ite_eq_right (not_lt.mpr u.head_pass)] at hc
  split at hc
  next h =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rw [← Nat.cast_max] at h₂
    exact center_mul u.score_lo h₂ (h.resolve_left (not_lt.mpr h₁))
  split at hc
  next h =>
    have hj₁ : j = 1 := by simpa using h
    exact (u.no_flat hj₁ (by simpa using hc)).elim
  next h =>
    have hj₁ : j ≠ 1 := by simpa using h
    split at hc
    · contradiction
    next h' =>
      rcases u.contact_test (le_of_not_gt h') with ⟨hr,hj₂⟩|⟨hj₂,ht⟩|h''
      · apply u.unlisted_pass hr
        simpa [hj₂] using hc
      · simp [hj₂,ht] at hc
      exact (hj₁ h'').elim

lemma max_range :
    max 1 ((p.h*low-r*A)/AA) ≤ j ∧
    j ≤ min (Nat.sqrt d) ((p.H*high+r*A)/AA) := by
  have ha := apos
  have haa := aapos
  obtain ⟨i,hi,hj⟩ := u.attained
  have h := component_le_length (residual a k) i
  rw [length,residual_sq u.norm.unit,sqrt_sq (radius_nonneg _ _)] at h
  simp only [residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hi,hj] at h
  have hh := (le_div_iff₀ ha).mp (h.trans u.rad_hi)
  have hl := u.head_errors.1.trans hh
  have hu := u.head_errors.2.trans hh
  have hj' := coordinate_mass k i
  rw [hj,u.mass_eq,pow_two] at hj'
  refine ⟨max_le u.max_pos ?_,le_min (Nat.le_sqrt.mpr (by exact_mod_cast hj')) ?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    refine (down_le _ _).trans ((div_le_iff₀ haa).mpr ?_)
    apply cut_le _ _ (by positivity)
    rw [Nat.cast_mul,Nat.cast_mul,aa_sq]
    field_simp at hl
    linarith only [hl]
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < AA)]
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    rw [aa_sq]
    field_simp at hu
    linarith only [hu]

end RowInput

lemma head_witness (ha : Path.Normalized a H β) (hk : Active a H β k)
    (hm : mass k = d) (hu : d ≤ 7000) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 84 ∧ (∃ i, a i = H ∧ vec k i = (j:ℝ)) ∧
      ∀ i, (k i).natAbs ≤ j := by
  obtain ⟨i,hi⟩ := ha.attained
  let o : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have h₁ : a o = H := le_antisymm (ha.top o) (hi.ge.trans (ha.sorted (show o ≤ i from Nat.zero_le _)))
  let j := (k o).natAbs
  have h₂ (t : Fin n) : (k t).natAbs ≤ j := by
    have h := hk.sorted (show o ≤ t from Nat.zero_le _)
    have he : 0 ≤ k t := hk.nonneg t
    unfold j
    omega
  have h₃ := vec_abs_eq hk.nonneg o
  refine ⟨j,?_,?_,⟨o,h₁,h₃⟩,h₂⟩
  · by_contra! h
    have h₄ : vec k = 0 := by
      funext t
      rw [vec_abs_eq hk.nonneg,show (k t).natAbs = 0 by have := h₂ t; omega]
      simp
    have := hk.pos
    simp [score,h₄,dot] at this
  · have h₅ := coordinate_mass k o
    rw [h₃,hm] at h₅
    have h₆ : j^2 ≤ d := by exact_mod_cast h₅
    nlinarith

end
end Halfspace.Two.Sel.Middle
