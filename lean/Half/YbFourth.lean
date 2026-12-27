import Half.FlatTools

/-! # Fourth moment from one exchange identity and the off-diagonal covariance -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

theorem Ex_four (a : Fin n → ℝ) : Ex (fun x => lin a x ^ 4) = 3 * (dot a a) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  induction n with
  | zero => simp [Ex, lin, dot]
  | succ n ih =>
    have h : ∀ x : Cube n, (lin a (Fin.cons true x) ^ 4 + lin a (Fin.cons false x) ^ 4) / 2
        = lin (Fin.tail a) x ^ 4 + 6 * a 0 ^ 2 * lin (Fin.tail a) x ^ 2 + a 0 ^ 4 := fun x => by
      simp only [lin_cons, sg, ite_true, Bool.false_eq_true, ite_false]; ring
    rw [Ex_succ, Ex_congr h, Ex_add, Ex_add, Ex_mul_left, Ex_const, ih, Ex_sq, dot_succ, Fin.sum_univ_succ]
    simp only [Fin.tail]; ring

lemma swaps_four (ha : ∑ i, a i = 0) :
    8 * dot a a ^ 2 ≤ ∑ i, ∑ j, (a i - a j)^4 := by
  have h (i j : Fin n) : (a i-a j)^4 = a i^4 + a j^4 - 4*a i^3*a j - 4*a i*a j^3 + 6*a i^2*a j^2 := by ring
  have he : ∑ i, ∑ j, (a i-a j)^4 = 2*n*(∑ i, a i^4) + 6*dot a a^2 := by
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ha, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, dot_self_eq]
    ring
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => a i^2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one, ← pow_mul] at hc
  rw [he, dot_self_eq]
  norm_num at hc; linarith

lemma sm_sub (f g : Slice n → ℝ) : sm (fun x => f x - g x) = sm f - sm g := E_sub _ _

lemma fourth_edge (f : TestFn n q) (m : Move n q) :
    E (fun x y => f x y ^ 3 * changeAt m f x y) =
      3/2*E (fun x y => f x y ^ 2*changeAt m f x y ^ 2) - 1/4*E (fun x y => changeAt m f x y ^ 4) := by
  let T := fun s t : ℝ => s^3*(s-t) - 3/2*(s^2*(s-t)^2) + 1/4*(s-t)^4
  have hi (s t : ℝ) : T t s = -T s t := by unfold T; ring
  have hh := exchange m f f (fun s t _ => T s t)
  have he (x : Slice n) (y : Cube q) : T (step m f x y) (f x y) = -T (f x y) (step m f x y) := hi _ _
  rw [E_congr he, E_neg] at hh
  simp only [T, E_add, E_sub, E_mul_left] at hh
  unfold changeAt; linarith

lemma fourth_identity (f : TestFn n q) (h : op f = f) :
    E (fun x y => f x y^4) =
      3/2*E (fun x y => f x y^2*gamma f 2 x y) - 1/4*E (gamma f 4) := by
  have he (x : Slice n) (y : Cube q) :
      f x y ^ 4 = ∑ m : Move n q, rate m * (f x y^3*changeAt m f x y) := by
    simp only [mul_left_comm (rate _) (f x y ^ 3), ← mul_sum]
    change _ = f x y^3 * op f x y
    rw [h]; ring
  rw [E_congr he]
  unfold gamma
  simp only [mul_sum, mul_left_comm (_ ^ 2) (rate _), E_sum, E_mul_left, fourth_edge, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma fourth_bit (he : Even n) (a : Fin n → ℝ) (i j : Fin n) :
    sm (fun x : Slice n => ((a i-a j)*(sg (x.val i)-sg (x.val j)))^4) =
      (a i-a j)^4*(8*n/(n-1)) := by
  by_cases hij : i = j
  · simp [hij, sm_const]
  have he' (s t : Bool) : (sg s-sg t)^4 = 8-8*(sg s*sg t) := by cases s <;> cases t <;> norm_num [sg]
  simp only [mul_pow, he', sm_mul, sm_sub, sm_const, slice_cov he i j hij]
  have hh : (n:ℝ) ≠ 1 := by
    have h : 2 ≤ n := by have := i.isLt; have := j.isLt; omega
    have : (2:ℝ) ≤ n := by exact_mod_cast h
    linarith
  field_simp; ring

lemma fourth_change (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) :
    32 * dot a a ^ 2 / (n-1) ≤ E (gamma (form a (0 : Fin 0 → ℝ)) 4) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have hs (i j : Fin n) (x : Slice n) (y : Cube 0) : changeAt (.inl (i,j)) (form a 0) x y =
      (a i-a j)*(sg (x.val i)-sg (x.val j)) := by
    simp only [changeAt, step, form, add_sub_add_right_eq_sub]
    exact swap_diff _ _ _ _
  unfold gamma
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, univ_eq_empty, sum_empty, mul_zero, add_zero,
    rate, hs, E_pure, sm_sum, sm_mul, fourth_bit he, ← sum_mul, ← mul_sum]
  have hh := swaps_four ha
  field_simp; linarith

lemma slice_fourth (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) :
    sm (fun x : Slice n => lin a x.val ^ 4) ≤ 3*((n:ℝ)*dot a a/(n-1))^2 := by
  have hh := fourth_identity _ (op_form hn he ha (0 : Fin 0 → ℝ))
  have h (x : Slice n) (y : Cube 0) : form a 0 x y ^ 2 * gamma (form a 0) 2 x y =
      2*dot a a*lin a x.val ^ 2 + 2/n*lin a x.val ^ 4 := by
    rw [gamma_form hn he ha]
    simp only [form, lin_zero, add_zero, dot_zero_left]; ring
  rw [E_congr h] at hh
  have ht : E (fun x y => form a (0 : Fin 0 → ℝ) x y ^ 4) = sm (fun x : Slice n => lin a x.val ^ 4) := by
    simp only [form, lin_zero, add_zero, E_pure]
  rw [ht, E_add, E_mul_left, E_mul_left, E_pure, E_pure, slice_second he ha] at hh
  apply fourth_pure (by exact_mod_cast hn)
  have hg := fourth_change hn he ha
  simp only [div_eq_mul_inv] at hh hg ⊢
  linarith

theorem form_fourth (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) :
    E (fun x y => form a b x y ^ 4) ≤ 3 * E (fun x y => form a b x y ^ 2)^2 := by
  have hh (x : Slice n) : Ex (fun y => form a b x y ^ 4) =
      lin a x.val ^ 4 + 6*lin a x.val ^ 2*dot b b + Ex (fun y => lin b y^4) := by
    have h (s t : ℝ) : (s+t)^4 = s^4+4*s^3*t+6*s^2*t^2+4*s*t^3+t^4 := by ring
    simp only [form, h, Ex_add, Ex_mul_left, Ex_const, free_zero, free_odd b 3 (by decide), Ex_sq,
      mul_zero, add_zero]
  rw [form_second he ha, E_sm]
  simp only [hh, sm_add, sm_mul', sm_mul, slice_second he ha, sm_const, Ex_four]
  linarith [slice_fourth hn he ha, show 0 ≤ ∑ i, b i^4 from sum_nonneg fun _ _ => by positivity]

end
end Halfspace.Y
