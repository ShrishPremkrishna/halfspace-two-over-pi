import Half.YbOpp

/-! # Projection onto the sum of two slice bits -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {i j : Fin n} {a : Fin n → ℝ} {b : Fin q → ℝ}

lemma same_A (hn : 6 ≤ n) :
    √(2-4/(n:ℝ)) * m0 n ≤ (n:ℝ)*(2-4/n)/(n-1)/2 := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have h₂ : 0 < (2:ℝ)-4/n := by rw [sub_pos,div_lt_iff₀ h₀]; linarith
  have h₃ : 0 ≤ 1 - 1/((n:ℝ)-1)^2 := by rw [sub_nonneg,div_le_one (by positivity)]; nlinarith
  apply (abs_le_of_sq_le_sq' _ (by positivity)).2
  rw [m0,mul_pow, sq_sqrt h₂.le, sq_sqrt (div_nonneg h₃ (by norm_num))]
  exact le_of_eq (by field_simp; ring)

lemma same_data (hn : 6 ≤ n) (he : Even n) (hij : i ≠ j) :
    PairData (unitC i 1 + unitC j 1) (0 : Fin q → ℝ) (√(2-4/(n:ℝ))) (m0 n)
      (n*m0 (n-2)/(2*(n-1))) := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith
  have h₂ : 0 < (2:ℝ)-4/n := by rw [sub_pos,div_lt_iff₀ h₀]; linarith
  let c := unitC i 1 + unitC j 1
  have hc : dot c c = 2-4/n := by
    unfold c; rw [dot_add_self,unitC_sq,unitC_sq,unitC_dot (unitC_sum i 1)]
    simp only [unitC,Pi.single_eq_of_ne hij.symm,div_eq_mul_inv]; ring
  have hx (x : Slice n) (y : Cube q) : form c 0 x y = sg (x.val i) + sg (x.val j) := by
    simp [c,form,lin_add,unitC_lin he]
  refine pair_data he (sqrt_pos.mpr h₂) (by simp [sum_add_distrib, unitC_sum])
    (by rw [sq_sqrt h₂.le,dot_zero_left, add_zero]; exact hc)
    (by rw [sq_sqrt h₂.le]; linarith [show (0:ℝ) ≤ 4/n by positivity]) ?_ ?_ ?_
  · intro x y
    change form c 0 x y = 0 ∨ form c 0 x y = 2 ∨ form c 0 x y = -2
    rw [hx]
    rcases sign_options (x.val i) with hi|hi <;> rcases sign_options (x.val j) with hj|hj <;>
      rw [hi,hj] <;> norm_num
  · rw [hc,dot_zero_left,add_zero]; exact same_A hn
  intro u v hu hv ho
  rw [dot_zero_right, add_zero] at ho
  have hs : u i + u j = 0 := by simpa only [dot_add_right,unitC_dot hu,mul_one] using ho
  have hh : (1:ℝ)^2 ≤ dot u u + dot v v - 2*u i*u j - (u i+u j)^2/(n-2) := by
    rw [hv,hs]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,zero_div]
    rw [show u j = -u i by linarith]; nlinarith [sq_nonneg (u i)]
  have ht (x : Slice n) (y : Cube q) : (if form c 0 x y = 0 then (1:ℝ) else 0) = mismatch i j x := by
    rw [hx,mismatch]; cases x.val i <;> cases x.val j <;> norm_num [sg]
  change _ ≤ dot u (unitC i 1 + unitC j 1) / _ + E (fun x y => |form u v x y| * (if form c 0 x y = 0 then 1 else 0))
  simp only [ho, zero_div, zero_add, ht]
  exact le_trans (le_of_eq (by ring)) (mismatch_lower hn he hij u v hu hh)

end
end Halfspace.Y
