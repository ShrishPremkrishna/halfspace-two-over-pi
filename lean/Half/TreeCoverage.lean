import Half.TreeRows
import Half.TreeBlock

/-! # Coarse shell coverage from the exact contact table -/
namespace Halfspace.Two.Trees
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ}

def excess (k : Fin n → ℤ) := (∑ i, vec k i ^ 4) - mass k

lemma excess_eq (k : Fin n → ℤ) :
    excess k = ∑ i, (((k i).natAbs:ℝ)^4 - ((k i).natAbs:ℝ)^2) := by
  rw [excess,mass,dot_self_eq,← sum_sub_distrib]
  simp only [← Sel.vec_natAbs,Even.pow_abs (by decide : Even 4),sq_abs]

lemma component_small (hm : mass k ≤ 160) (he : excess k ≤ 7 * mass k) (i : Fin n) :
    (k i).natAbs ≤ 5 := by
  rw [excess_eq] at he
  have hn (j : Fin n) : 0 ≤ ((k j).natAbs:ℝ)^4 - ((k j).natAbs:ℝ)^2 := by
    rcases Nat.eq_zero_or_pos (k j).natAbs with h|h
    · simp [h]
    have hl : (1:ℝ) ≤ (k j).natAbs := by exact_mod_cast h
    exact sub_nonneg.mpr (pow_le_pow_right₀ hl (by decide))
  have h := (single_le_sum (fun j _ => hn j) (mem_univ i)).trans he
  by_contra! hi
  have hl : (6:ℝ) ≤ (k i).natAbs := by exact_mod_cast hi
  have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) hl 2
  nlinarith only [hm,h,hx,sq_nonneg (((k i).natAbs:ℝ)^2-36)]

lemma counts (hk : ∀ i, (k i).natAbs ≤ 5) :
    mass k = 25*(multiplicity k 5:ℝ) + 16*multiplicity k 4 + 9*multiplicity k 3 +
        4*multiplicity k 2 + multiplicity k 1 ∧
    excess k = 600*(multiplicity k 5:ℝ) + 240*multiplicity k 4 + 72*multiplicity k 3 +
        12*multiplicity k 2 := by
  have hc (j : ℕ) : (multiplicity k j:ℝ) =
      ∑ i, if (k i).natAbs = j then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  constructor
  · simp only [mass,dot_self_eq,hc,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sq_abs,Sel.vec_natAbs]
    have hi := hk i
    interval_cases (k i).natAbs <;> norm_num
  · simp only [excess_eq,hc,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hk i
    interval_cases (k i).natAbs <;> norm_num

lemma coarse_listed (hp : (∑ i, k i) % 2 = 0) (he : excess k ≤ 7 * mass k)
    (h : 40 < mass k ∨ ∃ i, 2 < (k i).natAbs) :
    Listed upperContacts k 0.70 := by
  by_cases hl : 162 ≤ mass k
  · right; left
    exact ⟨hl,(div_le_iff₀ (by linarith : 0 < mass k)).mpr
      (by unfold excess at he; linarith),by norm_num⟩
  obtain ⟨j,hj⟩ := Sel.mass_even hp
  have ht : j ≤ 80 := by
    have hk : (j:ℝ) < 81 := by linarith
    have : j < 81 := by exact_mod_cast hk
    omega
  have hm : mass k ≤ 160 := by
    have : (j:ℝ) ≤ 80 := by exact_mod_cast ht
    linarith
  have hk := component_small hm he
  obtain ⟨hd,hx⟩ := counts hk
  have hd' : 25*multiplicity k 5 + 16*multiplicity k 4 + 9*multiplicity k 3 +
      4*multiplicity k 2 + multiplicity k 1 = 2*j := by exact_mod_cast hd.symm.trans hj
  have he' : 600*multiplicity k 5 + 240*multiplicity k 4 + 72*multiplicity k 3 +
      12*multiplicity k 2 ≤ 14*j := by
    rw [hx,hj,← mul_assoc] at he
    norm_num at he
    exact_mod_cast he
  by_cases hg : 0 < multiplicity k 5 + multiplicity k 4 + multiplicity k 3
  · obtain ⟨r,hr,h₁,h₂,h₃,h₄,h₅,hr'⟩ := large_row ht hd' he' hg
    right; right
    refine ⟨r,hr,⟨hk,h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm⟩,?_⟩
    have : (700:ℝ) ≤ r.milli := by exact_mod_cast hr'
    linarith
  have pos (i : Fin n) : 0 < multiplicity k (k i).natAbs :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have small (i : Fin n) : (k i).natAbs ≤ 2 := by
    have hi := hk i
    have hi' := pos i
    interval_cases (k i).natAbs <;> omega
  have hd40 : 40 < mass k := h.resolve_right (by rintro ⟨i,hi⟩; exact hi.not_ge (small i))
  have hj' : 20 < j := by
    have : (20:ℝ) < j := by linarith
    exact_mod_cast this
  by_cases hb : 0 < multiplicity k 2
  · obtain ⟨r,hr,h₁,h₂,h₃,h₄,h₅,hr'⟩ := Sel.profile_row (u := multiplicity k 1)
      (b := multiplicity k 2) (c := 0) ht (by unfold Sel.startMass; simp; omega)
      (by omega) (by omega) (by decide)
    right; right
    refine ⟨r,hr,⟨hk,h₁.symm,h₂.symm,by omega,by omega,by omega⟩,?_⟩
    have : (700:ℝ) ≤ r.milli := by exact_mod_cast hr'
    linarith
  left
  refine ⟨fun i => ?_,by norm_num⟩
  have hi := small i
  have hi' := pos i
  have : (k i).natAbs ≠ 2 := by intro hi; rw [hi] at hi'; omega
  rw [← Int.natCast_natAbs]
  exact_mod_cast (show (k i).natAbs ≤ 1 by omega)

end
end Halfspace.Two.Trees
