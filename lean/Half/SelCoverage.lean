import Half.SelRatio
import Half.SelTable

/-! # Contact coverage for small coefficients on the short-radius branch -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}

lemma component_le_length (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ length v := by
  rw [length, ← sqrt_sq_eq_abs, dot_self_eq]
  exact sqrt_le_sqrt <| single_le_sum (f := fun j => v j^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma vec_natAbs (k : Fin n → ℤ) (i : Fin n) : |vec k i| = ((k i).natAbs:ℝ) := by
  unfold vec
  simp

lemma head_error {H : ℝ} (hs : 0 ≤ score a k) (hu : ∀ i, |a i| ≤ H) (i : Fin n) :
    ((k i).natAbs:ℝ) ≤ H*score a k + |residual a k i| := by
  rw [← vec_natAbs]
  have h := abs_sub_abs_le_abs_sub (vec k i) (score a k * a i)
  rw [abs_sub_comm, abs_mul, abs_of_nonneg hs] at h
  simp only [residual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [h, mul_le_mul_of_nonneg_left (hu i) hs]

lemma head_cap {H : ℝ} (ha : dot a a = 1) (hs : 0 ≤ score a k)
    (hu : ∀ i, |a i| ≤ H) (i : Fin n) :
    ((k i).natAbs:ℝ) ≤ H*score a k + radius a k := by
  refine (head_error hs hu i).trans (add_le_add le_rfl ?_)
  have h := component_le_length (residual a k) i
  rwa [length, residual_sq ha, sqrt_sq (radius_nonneg _ _)] at h

lemma multiplicity_bound {H v : ℝ} {j : ℕ} (ha : dot a a = 1) (hs : 0 ≤ score a k)
    (hu : ∀ i, |a i| ≤ H) (hv : 0 ≤ v) (hj : H*score a k+v ≤ j) :
    (multiplicity k j : ℝ)*v^2 ≤ radius a k^2 := by
  rw [← residual_sq ha, dot_self_eq, multiplicity, ← nsmul_eq_mul, ← sum_const]
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  next hi =>
    have h := head_error hs hu i
    rw [hi] at h
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hv]; linarith)
  exact sq_nonneg _

lemma mass_counts (hk : ∀ i, (k i).natAbs ≤ 3) :
    mass k = ((multiplicity k 1:ℝ) + 4*multiplicity k 2 + 9*multiplicity k 3) := by
  have hc (j : ℕ) : (multiplicity k j:ℝ) =
      ∑ i, if (k i).natAbs = j then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [mass, dot_self_eq, hc, hc, hc, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sq_abs, vec_natAbs]
  have hi := hk i
  interval_cases (k i).natAbs <;> norm_num

lemma mult_zero {j : ℕ} (hh : ∀ i, (k i).natAbs < j) : multiplicity k j = 0 := by
  simp [multiplicity, fun i => (hh i).ne]

lemma short_listed (ha : dot a a = 1) (hu : ∀ i, |a i| ≤ 0.20)
    (he : (∑ i, k i) % 2 = 0) (hs : 0 < score a k) (hr : radius a k ≤ 0.692)
    (hd : mass k < 162) : Listed upperContacts k 0.70 := by
  obtain ⟨j,hj⟩ := mass_even he
  have hj' : j ≤ 80 := by
    have : (j:ℝ) < 81 := by linarith
    have : j < 81 := by exact_mod_cast this
    omega
  have hm : mass k ≤ 160 := by
    have : (j:ℝ) ≤ 80 := by exact_mod_cast hj'
    linarith
  have hs' : score a k ≤ 12.65 := by nlinarith [score_sq ha k]
  have hk (i : Fin n) : (k i).natAbs ≤ 3 := by
    have hi : ((k i).natAbs:ℝ) < 4 := by linarith [head_cap ha hs.le hu i]
    have : (k i).natAbs < 4 := by exact_mod_cast hi
    omega
  have hc : multiplicity k 3 ≤ 2 := by
    have hh := multiplicity_bound (j := 3) ha hs.le hu (show (0:ℝ) ≤ 0.47 by norm_num)
      (by push_cast; linarith)
    have h : (multiplicity k 3:ℝ) < 3 := by nlinarith [radius_nonneg a k]
    have : multiplicity k 3 < 3 := by exact_mod_cast h
    omega
  by_cases hf : flat k
  · exact Or.inl ⟨hf, by norm_num⟩
  have hh : 36 ≤ mass k := by
    by_contra! h
    have hh : score a k < 6 := by nlinarith [score_sq ha k]
    apply hf
    intro i
    have h₁ : ((k i).natAbs:ℝ) < 2 := by linarith [head_cap ha hs.le hu i]
    have h₂ : (k i).natAbs < 2 := by exact_mod_cast h₁
    rw [← Int.natCast_natAbs]
    omega
  have hl : startMass (multiplicity k 3) ≤ 2*j := by
    unfold startMass
    split
    · rw [hj] at hh; exact_mod_cast hh
    next h =>
      have h₁ : 132 ≤ mass k := by
        by_contra! h₂
        have hh' : score a k < 11.5 := by nlinarith [score_sq ha k]
        apply h
        apply mult_zero
        intro i
        have h₃ : ((k i).natAbs:ℝ) < 3 := by linarith [head_cap ha hs.le hu i]
        exact_mod_cast h₃
      rw [hj] at h₁
      exact_mod_cast h₁
  have hcounts : multiplicity k 1 + 4*multiplicity k 2 + 9*multiplicity k 3 = 2*j := by
    exact_mod_cast (mass_counts hk).symm.trans hj
  have hb : 0 < multiplicity k 2 + multiplicity k 3 := by
    by_contra! h
    apply hf
    intro i
    have hne (u : ℕ) (h : multiplicity k u = 0) : (k i).natAbs ≠ u := by
      intro he'
      have hh' : 0 < multiplicity k u := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i,he'⟩⟩
      omega
    have := hk i
    have h₂ := hne 2 (by omega)
    have h₃ := hne 3 (by omega)
    rw [← Int.natCast_natAbs]
    omega
  obtain ⟨r, hrow,h₁,h₂,h₃,h₄,h₅,hr'⟩ := profile_row hj' hl hcounts hb hc
  refine Or.inr (Or.inr ⟨r,hrow,⟨fun i => (hk i).trans (by decide), h₁.symm, h₂.symm, h₃.symm,
    (mult_zero fun i => by have := hk i; omega).trans h₄.symm,
    (mult_zero fun i => by have := hk i; omega).trans h₅.symm⟩, ?_⟩)
  have : (700:ℝ) ≤ r.milli := by exact_mod_cast hr'
  linarith

end
end Halfspace.Two.Sel
