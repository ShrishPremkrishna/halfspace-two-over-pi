import Half.TestTwoParity

/-! # Energy and null-direction length for a merged odd pair -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b : Fin n → ℝ} {R : ℝ}

namespace OddPair
variable (a : OddPair k b) (h : SparseData k R 800 2)
include a

lemma pair_dot : dot (vec k) b = vec k a.i*a.s+vec k a.j*a.t := by
  conv_lhs => rw [a.eq]
  simp [dot,mul_add,sum_add_distrib]

include h
lemma pair_energy : vec k a.i ^ 2 + vec k a.j ^ 2 ≤ 0.108*mass k := by
  have hl : OddPrice (1/60) 16.2 := by constructor <;> norm_num
  have ht := h.weight_budget (W := 4.0075) (by linarith only [h.hi])
  rw [← add_sum_erase _ _ (mem_univ a.i),← add_sum_erase _ _
    (mem_erase.mpr ⟨a.ne.symm,mem_univ a.j⟩)] at ht
  have hn : 0 ≤ ∑ i ∈ (univ.erase a.i).erase a.j, defect4 (k i) :=
    sum_nonneg fun _ _ => defect4_nonneg _
  unfold vec
  linarith only [ht,hn,hl.bound _ a.odd_i,hl.bound _ a.odd_j,h.cutoff]

lemma pair_sum :
    (|vec k a.i|+|vec k a.j|)^2 ≤ 0.216*mass k := by
  rw [add_sq,sq_abs,sq_abs]
  have hs := sq_nonneg (|vec k a.i|-|vec k a.j|)
  rw [sub_sq,sq_abs,sq_abs] at hs
  linarith only [a.pair_energy h,hs]

lemma pair_sq : dot (vec k) b ^ 2 ≤ 0.216*mass k := by
  rw [a.pair_dot,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 2).trans ?_
  rw [abs_mul,abs_mul]
  rcases a.left with hl|hl <;> rcases a.right with hr|hr <;>
    simpa [hl,hr] using a.pair_sum h

lemma pair_abs : |dot (vec k) b| ≤ 0.017*mass k := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) h.pos.le)
  rw [sq_abs]
  linarith only [a.pair_sq h,mul_le_mul_of_nonneg_left h.cutoff h.pos.le,h.pos]

lemma length_min : 1.33 ≤ length k b := by
  apply le_of_sq_le_sq _ (show 0 ≤ length k b from sqrt_nonneg _)
  rw [pair_length h.pos a.pair]
  linarith only [(div_le_iff₀ h.pos).mpr (a.pair_sq h)]

lemma limited : Limited k (direction k b) 0.56 := by
  have hn := a.length_min h
  apply direction_limited h.pos (by linarith) a.pair h.even.gap
  linarith only [hn,(div_le_iff₀ h.pos).mpr (a.pair_abs h)]

lemma merged_mass : 0.892*mass k ≤ mass (a.merge k) ∧ mass (a.merge k) ≤ 1.108*mass k := by
  have he : |vec k a.i * vec k a.j| ≤ 0.054*mass k := by
    rw [abs_mul]
    have hs := sq_nonneg (|vec k a.i|-|vec k a.j|)
    rw [sub_sq,sq_abs,sq_abs] at hs
    linarith only [a.pair_energy h,hs]
  have ⟨hl,hu⟩ := abs_le.mp he
  rw [mass,dot_self_eq,mass,dot_self_eq,a.merge_sum k (fun x => x^2) (by norm_num)]
  simp only [mass,dot_self_eq] at hl hu
  rcases a.left with hs|hs <;> rcases a.right with ht|ht <;>
    simp only [vec,PairData.merge,ite_eq_right a.ne,hs,ht,add_zero] at * <;>
    push_cast <;> constructor <;> linarith only [hl,hu]

lemma merged_pos : 0 < mass (a.merge k) :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.pos) (a.merged_mass h).1

lemma half_pos : 0 < mass (halfBlock (a.merge k)) := by
  linarith only [a.merged_pos h,half_mass a.merged_even]

lemma ratio_norm : normFactor k ≤ 1.06*normFactor (a.merge k) := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (norm_pos (a.merged_pos h)).le)
  rw [mul_pow,norm_sq h.pos,norm_sq (a.merged_pos h)]
  linarith only [mul_le_mul_of_nonneg_left (a.merged_mass h).1 pi_pos.le,
    mul_pos pi_pos h.pos]

end OddPair
end
end Halfspace.Two.Test
