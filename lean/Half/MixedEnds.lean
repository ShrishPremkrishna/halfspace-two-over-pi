import Half.Flat
import Half.Matching

/-! # End cases of the two-weight problem

A flat of odd length is needed after dividing a pure block of twos by two.
The moment at the next even length gives enough room at radius .35. -/
namespace Halfspace
open Real Finset
theorem coef_odd (j : ℕ) : Ex (fun x : Cube (2 * j + 1) => Real.sign (lin (fun _ => 1) x) * sg (x 0)) = tie j := by
  have h : (tie j : ℝ) = ((2 * j).choose j : ℝ) / 2 ^ (2 * j) := by
    rw [tie, Nat.centralBinom_eq_two_mul_choose, pow_mul]; norm_num
  rw [coef_zero, h, ← Ex_card]
  refine Ex_congr fun x => ?_
  rw [lin_one]
  set c := #{i | x i = true}
  push_cast
  rcases lt_trichotomy c j with g | g | g
  · have g' : (c : ℝ) + 1 ≤ j := by exact_mod_cast g
    rw [ite_eq_right g.ne, Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]; norm_num
  · rw [ite_eq_left g, g, Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith)]; norm_num
  · have g' : (j : ℝ) + 1 ≤ c := by exact_mod_cast g
    rw [ite_eq_right g.ne', Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]; norm_num

namespace G
variable {n q : ℕ} {a : Fin (n+q) → ℝ}

lemma odd_moment (j q : ℕ) (v : Fin (2*j+1+q) → ℝ) :
    tie j * dot (flat (2*j+1) q) v ≤ Two.F v := by
  have h : Ex (fun x => Real.sign (lin (flat (2*j+1) q) x) * lin v x) =
      tie j * dot (flat (2*j+1) q) v := by
    rw [Y.Ex_join (finSumFinEquiv : Fin (2*j+1) ⊕ Fin q ≃ _), dot_flat]
    simp only [lin_flat, lin_split v, Ex_mul_left, Ex_add, Ex_const, mean_lin, add_zero]
    rw [Ex_mul_lin, dot, mul_sum]
    exact sum_congr rfl fun i _ => by rw [coef_symm, coef_odd, mul_comm]
  rw [← h]
  apply Ex_mono
  intro x
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _)

lemma odd_room (j : ℕ) :
    2/π * ((2*(j:ℝ)+1)+0.35^2) < ((2*(j:ℝ)+1)*tie j)^2 := by
  have he := Y.pn_wallis (even_two_mul (j+1)) (by omega)
  rw [Y.pn_even,tie_succ] at he
  push_cast at he
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by positivity))
  have ht : 0 < tie j := by rw [← Y.pn_even]; exact Y.pn_pos _
  have hj := Nat.cast_nonneg (α := ℝ) j
  rw [mul_pow, mul_pow]
  have h : (((2:ℝ)*(j+1)+1/2+1/(8*(2*(j+1))+4))*((2*j+1)/(2*j+2))^2)*
        (2*j+1+0.35^2) < (2*j+1)^2 := by
    field_simp
    ring_nf
    nlinarith [pow_nonneg hj 3, pow_nonneg hj 4, pow_nonneg hj 5]
  linarith only [mul_lt_mul_of_pos_right h (pow_pos ht 2)]

lemma odd_flat (hn : Odd n) (ha : dot a a = 1) (hp : 0 < dot a (flat n q))
    (hc : (n:ℝ)^2 ≤ dot a (flat n q)^2 * (n + 0.35^2)) : 2/π < W a := by
  obtain ⟨j,rfl⟩ := hn
  have ht : 0 < tie j := by rw [← Y.pn_even]; exact Y.pn_pos _
  have hs := odd_moment j q a
  rw [dot_comm] at hs
  refine lt_of_lt_of_le ?_ ((pow_le_pow_left₀ (mul_pos ht hp).le hs 2).trans
    (W_ge_abs a ((dot_self_eq a).symm.trans ha)))
  push_cast at hc
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2*(j:ℝ)+1)+0.35^2 by positivity)
  linarith only [odd_room j, mul_le_mul_of_nonneg_left hc (sq_nonneg (tie j))]

lemma pure_twos (hn : 0 < n) (ha : Bad 0.63662 a) (hw : W a ≤ 2/π)
    (hp : 0 < score a n 0)
    (hc : (4*(n:ℝ))^2 ≤ score a n 0 ^ 2 * (4*n + 0.7^2)) : False := by
  have h : score a n 0 = 2 * dot a (flat n q) := by
    rw [score, Nat.add_zero, dot_comm, dot_flat, head_front]; ring
  rw [h] at hp hc
  have h0 : 0 < dot a (flat n q) := by linarith
  rcases Nat.even_or_odd n with he|ho
  · exact sorted_flat hn he ha hw h0 (by nlinarith [sq_nonneg (dot a (flat n q))])
  exact hw.not_gt (odd_flat ho ha.unit h0 (by linarith))

end G
end Halfspace
