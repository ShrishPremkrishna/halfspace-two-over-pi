import Half.YbAgree

/-! # Projection onto the difference of two slice bits -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {i j : Fin n} {a : Fin n → ℝ} {b : Fin q → ℝ}

lemma opposite_data (hn : 12 ≤ n) (he : Even n) (hij : i ≠ j) :
    PairData (unitC i 1 - unitC j 1) (0 : Fin q → ℝ) (√2) (n/(√2*(n-1))) 0.20 := by
  let c := unitC i 1 - unitC j 1
  have hc : dot c c = 2 := by
    unfold c; rw [dot_sub_self,unitC_sq,unitC_sq,unitC_dot (unitC_sum i 1)]
    simp only [unitC,Pi.single_eq_of_ne hij.symm]; ring
  have hx (x : Slice n) (y : Cube q) : form c 0 x y = sg (x.val i) - sg (x.val j) := by
    simp [c,form,lin_sub,unitC_lin he]
  have h₂ : (√2)^2 = 2 := sq_sqrt (by norm_num)
  refine pair_data he (by positivity) (by simp [sum_sub_distrib, unitC_sum])
    (by rw [h₂,dot_zero_left,add_zero]; exact hc) h₂.le ?_ ?_ ?_
  · intro x y
    change form c 0 x y = 0 ∨ form c 0 x y = 2 ∨ form c 0 x y = -2
    rw [hx]
    rcases sign_options (x.val i) with hi|hi <;> rcases sign_options (x.val j) with hj|hj <;>
      rw [hi,hj] <;> norm_num
  · rw [hc,dot_zero_left,add_zero,← div_div, mul_div_assoc',mul_div_cancel₀ _ (by positivity)]
    exact le_of_eq (by ring)
  intro u v hu hv ho
  rw [dot_zero_right, add_zero] at ho
  have hs : u i = u j := by
    rw [dot_sub_right,unitC_dot hu,unitC_dot hu] at ho
    linarith
  have ht (x : Slice n) (y : Cube q) : (if form c 0 x y = 0 then (1:ℝ) else 0) = matchBit i j x := by
    rw [hx,matchBit]; cases x.val i <;> cases x.val j <;> norm_num [sg]
  change _ ≤ dot u (unitC i 1 - unitC j 1) / _ + E (fun x y => |form u v x y| * (if form c 0 x y = 0 then 1 else 0))
  simp only [ho, zero_div, zero_add, ht]
  exact match_lower hn he hij hu hs hv

end
end Halfspace.Y
