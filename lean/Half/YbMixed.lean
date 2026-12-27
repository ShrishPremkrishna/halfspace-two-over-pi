import Half.YbFree

/-! # Projection onto one slice bit and one free bit -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ} {i : Fin n} {j : Fin q} {s t : ℝ}

lemma sq_le_dot (a : Fin n → ℝ) (i : Fin n) : a i ^ 2 ≤ dot a a := by
  rw [dot_self_eq]
  exact single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

def unitC (i : Fin n) (s : ℝ) : Fin n → ℝ := fun j => (Pi.single i s : Fin n → ℝ) j - s/n

lemma unitC_sum (i : Fin n) (s : ℝ) : ∑ l, unitC i s l = 0 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := i.isLt; omega)
  simp only [unitC, Pi.single_apply, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, sum_ite_eq', mem_univ, ite_true, mul_div_cancel₀ _ hn, sub_self]

lemma unitC_dot (ha : ∑ i, a i = 0) (i : Fin n) (s : ℝ) : dot a (unitC i s) = a i*s := by
  simp only [dot, unitC, mul_sub, sum_sub_distrib, ← sum_mul, ha, zero_mul, sub_zero]
  exact dot_at _ _ _

lemma unitC_sq (i : Fin n) (s : ℝ) : dot (unitC i s) (unitC i s) = (1-1/n)*s^2 := by
  rw [unitC_dot (unitC_sum i s)]
  simp only [unitC, Pi.single_eq_same, div_eq_mul_inv]; ring

lemma unitC_lin (he : Even n) (x : Slice n) (i : Fin n) (s : ℝ) :
    lin (unitC i s) x.val = s * sg (x.val i) := by
  have h := centered_form he (Pi.single i s) (0 : Fin 0 → ℝ) (s/n) x (fun _ => true)
  unfold unitC; simpa [form, lin_at] using h

lemma mixed_data (hn : 6 ≤ n) (he : Even n) (i : Fin n) (j : Fin q)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    PairData (unitC i s) (Pi.single j t) (√(2-1/(n:ℝ))) (1/√(2-1/(n:ℝ))) (m0 n/2 - 1/(2*(n-1))) := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have h₁ : 1/(n:ℝ) ≤ 1 := by rw [div_le_one hn₀]; linarith
  have hp : (0:ℝ) < 2-1/n := by linarith
  have hc : dot (unitC i s) (unitC i s) = 1-1/n := by
    rw [unitC_sq, show s^2 = 1 by rcases hs with rfl|rfl <;> norm_num, mul_one]
  have hd : dot (Pi.single j t) (Pi.single j t) = 1 := by
    rw [dot_at, Pi.single_eq_same]; rcases ht with rfl|rfl <;> norm_num
  have hx (x : Slice n) (y : Cube q) : form (unitC i s) (Pi.single j t) x y =
      s*sg (x.val i) + t*sg (y j) := by rw [form,unitC_lin he,lin_at]
  refine pair_data he (sqrt_pos.mpr hp) (unitC_sum i s) (by rw [hc,hd,sq_sqrt hp.le]; ring)
    (by rw [sq_sqrt hp.le]; linarith [show 0 ≤ 1/(n:ℝ) by positivity]) ?_ ?_ ?_
  · intro x y; rw [hx]
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      rcases sign_options (x.val i) with hi|hi <;> rcases sign_options (y j) with hj|hj <;>
      rw [hi,hj] <;> norm_num
  · rw [mul_one_div, div_self (by positivity), hc, hd]
    field_simp; linarith
  intro u v hu hv ho
  have hflip (x : Slice n) (y : Cube q) :
      form (unitC i s) (Pi.single j t) x y = 0 ↔ form (unitC i s) (Pi.single j t) x (fl j y) ≠ 0 := by
    rw [hx, hx, sg_fl, ite_eq_left rfl]
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      rcases sign_options (x.val i) with hi|hi <;> rcases sign_options (y j) with hj|hj <;>
      rw [hi,hj] <;> norm_num
  let w := v - Pi.single j (v j)
  let z := u + unitC i (u i)
  have hw : w j = 0 := by simp [w]
  have hw' (x : Slice n) (y : Cube q) : form z w x (fl j y) = form z w x y := by
    simp [form,lin_fl,hw]
  rw [unitC_dot hu, dot_at] at ho
  have hsq : u i ^ 2 = v j ^ 2 := by
    have h := congrArg (fun r => r^2) (show u i*s = -(v j*t) by linarith)
    rw [mul_pow, neg_sq, mul_pow, show s^2 = 1 by rcases hs with rfl|rfl <;> norm_num,
        show t^2 = 1 by rcases ht with rfl|rfl <;> norm_num] at h
    simpa using h
  have hz (x : Slice n) (y : Cube q) (h : form (unitC i s) (Pi.single j t) x y = 0) :
      form u v x y = form z w x y := by
    rw [hx] at h
    simp only [form, w, z, lin_add, lin_sub, lin_at, unitC_lin he]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      nlinarith [congrArg (fun r => r * sg (x.val i)) ho, congrArg (fun r => r * v j) h]
  have hlow : m0 n/2 ≤ E (fun x y => |form z w x y|)/2 := by
    apply m0_half (by omega) he
    · simp [z,sum_add_distrib,hu,unitC_sum]
    · unfold z w
      rw [dot_add_self, erase_sq, unitC_dot hu, unitC_sq]
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg (u i))]
  have hi : |u i| ≤ 1 := abs_le_of_sq_le_sq ((sq_le_dot u i).trans (by linarith [dot_self_nonneg v])) zero_le_one
  rw [unitC_dot hu, pair_cancel j hflip hw' hz]
  have hsmall : -1 ≤ u i * s := by rcases hs with rfl | rfl <;> linarith [abs_le.mp hi]
  have hh := div_le_div_of_nonneg_right hsmall (show 0 ≤ 2*((n:ℝ)-1) by positivity)
  rw [neg_div] at hh
  linarith

end
end Halfspace.Y
