import Half.SelProfiles

/-! # Reconstructing the short profile from multiplicities -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ}

lemma count_sum (k : Fin n → ℤ) (j : ℕ) :
    (multiplicity k j:ℝ) = ∑ i, if (k i).natAbs = j then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma count_mass (hk : ∀ i, (k i).natAbs ≤ 5) :
    mass k = (multiplicity k 1:ℝ) + 4*multiplicity k 2 + 9*multiplicity k 3 +
      16*multiplicity k 4 + 25*multiplicity k 5 := by
  simp only [mass,dot_self_eq,count_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sq_abs,vec_natAbs]
  have hi := hk i
  interval_cases (k i).natAbs <;> norm_num

lemma count_four (hk : ∀ i, (k i).natAbs ≤ 5) :
    (∑ i, vec k i ^ 4) = (multiplicity k 1:ℝ) + 16*multiplicity k 2 + 81*multiplicity k 3 +
      256*multiplicity k 4 + 625*multiplicity k 5 := by
  simp only [count_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Even.pow_abs (by decide : Even 4),vec_natAbs]
  have hi := hk i
  interval_cases (k i).natAbs <;> norm_num

lemma short_five (hp : 0 < mass k) (hu : mass k < 162) (hr : ratio k ≤ 8) :
    ∀ i, (k i).natAbs ≤ 5 := by
  rw [ratio,div_le_iff₀ hp] at hr
  intro i
  have h := single_le_sum (f := fun j => vec k j ^ 4)
    (fun j _ => by positivity) (mem_univ i)
  rw [← Even.pow_abs (by decide : Even 4),vec_natAbs] at h
  by_contra! hb
  have h₆ : (6:ℝ) ≤ (k i).natAbs := by exact_mod_cast (show 6 ≤ (k i).natAbs by omega)
  linarith only [pow_le_pow_left₀ (by norm_num) h₆ 4,h,hr,hu]

lemma count_pos {j : ℕ} (i : Fin n) (hi : (k i).natAbs = j) : 0 < multiplicity k j :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩

lemma short_numbers {j : ℕ} (hm : mass k = 2*j) (hp : 0 < mass k)
    (hr : ratio k ≤ 8) (hk : ∀ i, (k i).natAbs ≤ 5) :
    multiplicity k 1 + 4*multiplicity k 2 + 9*multiplicity k 3 +
      16*multiplicity k 4 + 25*multiplicity k 5 = 2*j ∧
    12*multiplicity k 2 + 72*multiplicity k 3 +
      240*multiplicity k 4 + 600*multiplicity k 5 ≤ 14*j := by
  constructor
  · exact_mod_cast (count_mass hk).symm.trans hm
  · rw [ratio,div_le_iff₀ hp,count_four hk] at hr
    have h : 12*(multiplicity k 2:ℝ)+72*multiplicity k 3+
        240*multiplicity k 4+600*multiplicity k 5 ≤ 14*j := by
      linarith only [hr,hm,count_mass hk]
    exact_mod_cast h

lemma count_not_flat (hk : ∀ i, (k i).natAbs ≤ 5) (hf : ¬ flat k) :
    0 < multiplicity k 2 + multiplicity k 3 + multiplicity k 4 + multiplicity k 5 := by
  unfold flat at hf
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  have hh := hk i
  rw [← Int.natCast_natAbs] at hi
  have hh' : 2 ≤ (k i).natAbs := by omega
  have hp := count_pos (k := k) i rfl
  interval_cases (k i).natAbs <;> omega

end
end Halfspace.Two.Sel.Middle
