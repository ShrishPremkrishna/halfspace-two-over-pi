import Half.TestTwoPrice

/-! # Transporting the cosine minorant from the half merge

The normalization of the shifted term costs at most 1.06. The
unshifted mass is exactly the original one, not an estimate.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b u v : Fin n → ℝ} {R : ℝ}

lemma half_ties (hq : odds k = 0) (f : Cube n → ℝ) :
    ties k f = ties (halfBlock k) f := by
  simp [ties,half_vec hq,lin_smul]

lemma half_tied (hq : odds k = 0) (f : Cube n → ℝ) :
    tied k f = 2*tied (halfBlock k) f := by
  have he : normFactor k = 2*normFactor (halfBlock k) := by
    rw [normFactor,normFactor,half_mass hq,
      show π*(4*mass (halfBlock k))/2 = 4*(π*mass (halfBlock k)/2) by ring,
      sqrt_mul (by norm_num),show √(4:ℝ) = 2 by norm_num]
  rw [tied,tied,he,half_ties hq,mul_assoc]

namespace OddPair
variable (a : OddPair k b) (h : SparseData k R 800 2)
include a

lemma all_ties (v : Fin n → ℝ) (f : ℝ → ℝ) :
    2*ties k (fun x => f (lin v x)) = ties (a.merge k) (fun x => f (lin (a.drop v) x)) := by
  rw [← a.expectation k v f]
  congr 1
  unfold ties
  apply Ex_congr
  intro x
  by_cases hx : lin (vec k) x = 0
  · simp [hx,a.cancel x hx]
  simp [hx]

lemma prob_eq : prob (a.merge k) = 2*prob k :=
  (a.all_ties 0 (fun _ => 1)).symm

include h
lemma full_shift (ho : dot (vec (a.merge k)) v = 0) (hv : dot v v = 1) :
    shifted (a.merge k) v 1.3 ≤ 2*0.481 := by
  rw [half_vec a.merged_even,dot_smul_left] at ho
  rw [shifted,half_tied a.merged_even]
  exact mul_le_mul_of_nonneg_left (a.merged_shift h (by linarith only [ho]) hv) (by norm_num)

lemma lift (ho : dot (vec k) u = 0) (hu : dot u u = 1)
    (hb : dot (direction k b) u = 0) :
    normFactor k * prob k - 1.06*0.481 ≤
      0.725*1.3*(normFactor k * ties k (fun x => |lin u x|)) := by
  have hn : 0 < length k b := by linarith only [a.length_min h]
  obtain ⟨v,hv,hv',hv''⟩ := a.remainder (a.merged_pos h) ho hu (direction_orth hn ho hb)
  have he := single_shift (by norm_num : (0:ℝ) < 1.3) le_rfl (a.full_shift h hv hv')
  have hh := he.trans (mul_le_mul_of_nonneg_left hv'' (by norm_num))
  rw [a.prob_eq,tied,← a.all_ties u (fun r => |r|)] at hh
  have hp := norm_pos h.pos
  have hm := norm_pos (a.merged_pos h)
  apply le_of_mul_le_mul_left _ hm
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,a.ratio_norm h]

lemma switch_bound (x : Cube n) :
    lin (direction k b) x ^ 2 ≤ 0.64 * dot (direction k b) (direction k b) * lin (vec k) x^2 := by
  have hn : 0 < length k b := by linarith only [a.length_min h]
  rw [direction_unit hn,mul_one]
  by_cases hx : lin (vec k) x = 0
  · rw [direction_lin hx,a.cancel x hx,hx]; norm_num
  have ht := pow_le_pow_left₀ (by positivity) (a.limited h x hx) 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at ht
  linarith only [ht]

end OddPair
end
end Halfspace.Two.Test
