import Half.SelCount
import Half.SelProfilesAll

/-! # The only exceptions to the uniform .70 test have maximum two -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ}

lemma listed_or_two (he : (∑ i, k i) % 2 = 0) (hp : 0 < mass k) (hr : ratio k ≤ 8) :
    Listed upperContacts k 0.70 ∨
    ((∀ i, (k i).natAbs ≤ 2) ∧ capTwo (multiplicity k 1) (multiplicity k 2) < 700 ∧
      Listed upperContacts k (capTwo (multiplicity k 1) (multiplicity k 2)/1000)) := by
  by_cases hu : 162 ≤ mass k
  · exact Or.inl (Or.inr (Or.inl ⟨hu,hr,by norm_num⟩))
  by_cases hf : flat k
  · exact Or.inl (Or.inl ⟨hf,by norm_num⟩)
  obtain ⟨j,hj⟩ := mass_even he
  have hj' : j ≤ 80 := by
    have h : (j:ℝ) < 81 := by linarith
    have : j < 81 := by exact_mod_cast h
    omega
  have hk := short_five hp (lt_of_not_ge hu) hr
  obtain ⟨hm,hr'⟩ := short_numbers hj hp hr hk
  obtain ⟨r,hmr,h₁,h₂,h₃,h₄,h₅,hp'⟩ :=
    profile_from hj' hm (count_not_flat hk hf) hr' (profiles_all (by omega))
  have hM : Matches k r := ⟨hk,h₁,h₂,h₃,h₄,h₅⟩
  by_cases hcap : 700 ≤ r.milli
  · have hl : (700:ℝ) ≤ r.milli := by exact_mod_cast hcap
    exact Or.inl (Or.inr (Or.inr ⟨r,hmr,hM,by linarith⟩))
  unfold profileCap at hp'
  split at hp'
  next h =>
    right
    refine ⟨?_,by omega,Or.inr (Or.inr ⟨r,hmr,hM,?_⟩)⟩
    · intro i
      have hh := hk i
      have hh' := count_pos (k := k) i rfl
      interval_cases (k i).natAbs <;> omega
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hp') (by norm_num)
  omega

lemma two_ratio (hp : 0 < mass k) (hk : ∀ i, (k i).natAbs ≤ 2) : ratio k ≤ 8 := by
  have hk' (i) : (k i).natAbs ≤ 5 := (hk i).trans (by decide)
  have h₃ := mult_zero (k := k) (j := 3) (fun i => by have := hk i; omega)
  have h₄ := mult_zero (k := k) (j := 4) (fun i => by have := hk i; omega)
  have h₅ := mult_zero (k := k) (j := 5) (fun i => by have := hk i; omega)
  rw [ratio,div_le_iff₀ hp,count_four hk',count_mass hk',h₃,h₄,h₅,Nat.cast_zero]
  linarith only [Nat.cast_nonneg (α := ℝ) (multiplicity k 1),
    Nat.cast_nonneg (α := ℝ) (multiplicity k 2)]

end
end Halfspace.Two.Sel.Middle
