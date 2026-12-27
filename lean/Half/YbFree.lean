import Half.YbCancel

/-! # Projection onto two free bits -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ} {i j : Fin q} {s t : ℝ}

lemma free_data (hn : 4 ≤ n) (he : Even n) (hij : i ≠ j)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    PairData (0 : Fin n → ℝ) (Pi.single i s + Pi.single j t) (√2) (1/√2) (m0 n/2) := by
  let d : Fin q → ℝ := Pi.single i s + Pi.single j t
  have hd : IsPair d := ⟨i,j,s,t,hij,hs,ht,by ext; simp [d,Pi.single_apply]⟩
  have h₂ : (√2)^2 = 2 := sq_sqrt (by norm_num)
  change PairData _ d _ _ _
  refine pair_data he (by positivity) (by simp) (by rw [hd.dot_self,dot_zero_left,zero_add,h₂]) h₂.le
    (fun x y => by simpa [form] using pair_vals hd y) ?_ ?_
  · rw [dot_zero_left, hd.dot_self, mul_zero, zero_div, zero_add, mul_one_div, div_self (by positivity)]
    norm_num
  intro u v hu hv ho
  have hx (x : Slice n) (y : Cube q) : form 0 d x y = s*sg (y i) + t*sg (y j) := by
    simp [form, d, lin_add, lin_at]
  have hflip (x : Slice n) (y : Cube q) : form 0 d x y = 0 ↔ form 0 d x (fl j y) ≠ 0 := by
    rw [hx, hx, sg_fl, sg_fl, ite_eq_left rfl, ite_eq_right hij]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      rcases sign_options (y i) with hi | hi <;> rcases sign_options (y j) with hj | hj <;>
      rw [hi,hj] <;> norm_num
  let w := v - Pi.single j (v j) + Pi.single i (v i)
  have hw : w j = 0 := by simp [w, hij.symm]
  have hw' (x : Slice n) (y : Cube q) : form u w x (fl j y) = form u w x y := by
    simp [form,lin_fl,hw]
  simp only [d, dot_zero_right, zero_add, dot_add_right, dot_at] at ho
  have hsq : v i ^ 2 = v j ^ 2 := by
    have h := congrArg (fun r => r^2) (show v i*s = -(v j*t) by linarith)
    rw [mul_pow, neg_sq, mul_pow, show s^2 = 1 by rcases hs with rfl|rfl <;> norm_num,
        show t^2 = 1 by rcases ht with rfl|rfl <;> norm_num] at h
    simpa using h
  have hz (x : Slice n) (y : Cube q) (h : form 0 d x y = 0) : form u v x y = form u w x y := by
    rw [hx] at h
    simp only [form, w, lin_add, lin_sub, lin_at]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      nlinarith [congrArg (fun r => r * sg (y i)) ho, congrArg (fun r => r * v j) h]
  rw [dot_zero_right, zero_div, zero_add, pair_cancel j hflip hw' hz]
  apply m0_half hn he hu
  rw [show w = _ from rfl, dot_add_self, erase_sq, dot_at, dot_at, Pi.single_eq_same,
    Pi.sub_apply, Pi.single_eq_of_ne hij]
  nlinarith [sq_nonneg (v i)]

end
end Halfspace.Y
