import Half.YdMoments
import Half.FlatTools

/-! # The phase on the balanced slice, averaged over perfect matchings -/

namespace Halfspace.Y.Matching
open Real Finset
noncomputable section

variable {n q : ℕ}

lemma pair_sum (he : Even n) (F : Fin n → ℝ) :
    ∑ i, F i = ∑ i, if i < i.rev then F i + F i.rev else 0 := by
  let G (i : Fin n) := if i < i.rev then F i else 0
  let H (i : Fin n) := if i < i.rev then F i.rev else 0
  have hh (i : Fin n) : F i = G i + H i.rev := by
    rcases lt_or_gt_of_ne (rev_ne he i) with h|h <;> simp [G,H,h,h.not_gt]
  calc
    _ = ∑ i, (G i + H i.rev) := sum_congr rfl fun i _ => hh i
    _ = ∑ i, (G i + H i) := by
      rw [sum_add_distrib, sum_add_distrib]
      exact congrArg ((∑ i, G i) + ·) (Equiv.sum_comp Fin.revPerm H)
    _ = _ := sum_congr rfl fun i _ => by unfold G H; split <;> simp

def patternBits (y : Cube n) : Cube n := fun i => if i < i.rev then y i else !y i.rev

lemma pattern_mem (he : Even n) (y : Cube n) :
    #{i | patternBits y i = true} = n/2 := by
  have h : lin (fun _ => 1) (patternBits y) = 0 := by
    rw [lin, pair_sum he]
    apply sum_eq_zero
    intro i _
    split
    · rename_i hi; simp [patternBits, hi, hi.not_gt, sg_not]
    rfl
  rw [lin_one] at h
  have h' : 2 * ((n/2 : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' he.two_dvd
  exact_mod_cast (show (#{i | patternBits y i = true} : ℝ) = ↑(n/2 : ℕ) by linarith)

def pattern (he : Even n) (y : Cube n) : Slice n := ⟨patternBits y, pattern_mem he y⟩

lemma sm_matching (he : Even n) (F : Slice n → ℝ) :
    sm F = avg (fun σ => Ex (fun y => F (permSlice σ (pattern he y)))) := by
  have h (y : Cube n) : avg (fun σ => F (permSlice σ (pattern he y))) = sm F := by
    simpa only [sm, E, Ex_const, avg] using perm_mean F (pattern he y)
  rw [← Ex_const (n := n) (sm F)]
  conv_lhs => arg 1; ext y; rw [← h y]
  simp only [Ex, avg, ← sum_div]
  rw [sum_comm]; ring

def delta (θ : Fin n → ℝ) (σ : Perm n) (i : Fin n) :=
  if i < i.rev then θ (σ.symm i) - θ (σ.symm i.rev) else 0

def loss (θ : Fin n → ℝ) (i j : Fin n) := sin (θ i - θ j)^2
def energy (θ : Fin n → ℝ) := ∑ i, sin (θ i)^2

lemma pattern_lin (he : Even n) (θ : Fin n → ℝ) (σ : Perm n) (y : Cube n) :
    lin θ (permSlice σ (pattern he y)).val = lin (delta θ σ) y := by
  unfold lin
  rw [← Equiv.sum_comp σ.symm, pair_sum he]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < i.rev
  · simp [delta, pattern, patternBits, hi, hi.not_gt, sg_not, add_mul, sub_eq_add_neg]
  simp [delta, hi]

lemma energy_delta (he : Even n) (θ : Fin n → ℝ) (σ : Perm n) :
    energy (delta θ σ) = cost (loss θ) σ := by
  rw [cost_eq, ← Equiv.sum_comp σ.symm, pair_sum he, eq_div_iff (by norm_num : (2:ℝ) ≠ 0),
    energy, sum_mul]
  apply sum_congr rfl
  intro i _
  have h (x y : ℝ) : sin (y-x)^2 = sin (x-y)^2 := by rw [← neg_sub, sin_neg, neg_sq]
  by_cases hi : i < i.rev
  · simp only [hi, ite_true, delta, mate, loss, Equiv.apply_symm_apply, Fin.rev_rev]
    rw [h (θ (σ.symm i)) (θ (σ.symm i.rev))]; ring
  simp [hi, delta]

lemma cos_product (θ : Fin n → ℝ) : |∏ i, cos (θ i)| ≤ exp (-(energy θ)/2) := by
  rw [abs_prod, energy, neg_div, sum_div, ← sum_neg_distrib, exp_sum]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs, sq (exp _), ← exp_add, show -(sin (θ i)^2/2) + -(sin (θ i)^2/2) =
    -sin (θ i)^2 by ring]
  linarith [add_one_le_exp (-sin (θ i)^2), sin_sq_add_cos_sq (θ i)]

lemma cos_bound (he : Even n) (θ : Fin n → ℝ) (φ : Fin q → ℝ) :
    E (fun x y => cos (form θ φ x y)) ≤
    avg (fun σ => exp (-(energy φ + cost (loss θ) σ)/2)) := by
  rw [E_sm, sm_matching he]
  apply avg_mono
  intro σ
  have h (x : Slice n) : Ex (fun y => cos (form θ φ x y)) =
      cos (lin θ x.val) * ∏ i, cos (φ i) := by
    simp only [form, add_comm (lin θ x.val), Ex_cos]
  simp only [h, pattern_lin, Ex_mul_right]
  have hc : Ex (fun y => cos (lin (delta θ σ) y)) = ∏ i, cos (delta θ σ i) := by
    simpa using Ex_cos (delta θ σ) 0
  rw [hc, neg_add, add_div, exp_add, mul_comm (exp _)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, ← energy_delta he]
  exact mul_le_mul (cos_product _) (cos_product _) (abs_nonneg _) (exp_pos _).le

end
end Halfspace.Y.Matching
