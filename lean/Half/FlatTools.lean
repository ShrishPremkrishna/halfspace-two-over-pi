import Half.SliceMoment
import Half.Wallis
import Half.SliceCube
import Half.Szarek

/-! # Extra identities from the large-coefficients slice proof -/
namespace Halfspace
open Real Finset
variable {n : ℕ}

theorem tie_succ (j : ℕ) : tie (j + 1) = tie j * ((2 * j + 1) / (2 * j + 2)) := by
  have h : ((j : ℝ) + 1) * ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * (j.centralBinom : ℝ) := by
    exact_mod_cast j.succ_mul_centralBinom_succ
  have e : ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * (j.centralBinom : ℝ) / (j + 1) := by
    rw [← h]; field_simp
  rw [tie, tie, e, pow_succ]; field_simp; ring

theorem D_sq_eq (a : Fin n → ℝ) (t : ℝ) : D a t ^ 2 = ∑ i, dpi (t * a i) ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem abs_prod_cos_le (a : Fin n → ℝ) (t : ℝ) : |∏ i, cos (t * a i)| ≤ exp (-(D a t) ^ 2 / 2) := by
  rw [abs_prod, D_sq_eq, neg_div, sum_div, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [← neg_div]; exact abs_cos_le _

lemma lin_int {n : ℕ} (k : Fin n → ℤ) (x : Cube n) : ∃ l : ℤ, lin (fun i => (k i : ℝ)) x = (∑ i, k i : ℤ) + 2 * l := by
  refine ⟨∑ i, if x i then 0 else -k i, ?_⟩
  rw [lin, Int.cast_sum, Int.cast_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> simp [sg]; ring

lemma sin_sq_ge (y : ℝ) : 4 / π ^ 2 * dpi y ^ 2 ≤ sin y ^ 2 := by
  have h1 : cos y ^ 2 = cos (dpi y) ^ 2 := by rw [← abs_cos_dpi, sq_abs]
  have h2 := sin_sq_add_cos_sq y
  have h3 := sin_sq_add_cos_sq (dpi y)
  have h4 := pow_le_pow_left₀ (by have := dpi_nonneg y; positivity) (mul_le_sin (dpi_nonneg y) (dpi_le y)) 2
  rw [mul_pow, div_pow] at h4
  linarith

end Halfspace

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ}

lemma slice_nonempty (n : ℕ) : Nonempty (Slice n) :=
  Fintype.card_pos_iff.mp (by exact_mod_cast slice_pos n)

section
variable (f : Slice n → Cube q → ℝ) (r : ℝ)
lemma E_neg : E (fun x y => -f x y) = -E f := by simp only [E, Ex_neg, sum_neg_distrib, neg_div]
lemma E_div : E (fun x y => f x y / r) = E f / r := by simp only [div_eq_mul_inv, E_mul_right]
end

lemma tie_pm (m : ℕ) : tie (m + 1) = pm (2 * ((m : ℝ) + 1)) := by
  induction m with
  | zero => norm_num [pm_two, tie, Nat.centralBinom_eq_two_mul_choose, Nat.choose]
  | succ m ih =>
    have h := pm_rec (show 1 < 2 * ((m : ℝ) + 1) by have := Nat.cast_nonneg (α := ℝ) m; linarith)
    rw [tie_succ (m + 1), ih]
    push_cast
    field_simp
    rw [show 2 * ((m : ℝ) + 1 + 1) = 2 * (m + 1) + 2 by ring]
    linarith

theorem pn_wallis (hn : Even n) (h2 : 2 ≤ n) :
    2 / π ≤ ((n : ℝ) + 1 / 2 + 1 / (8 * n + 4)) * pn n ^ 2 := by
  obtain ⟨m, hm⟩ := hn.two_dvd
  cases m with
  | zero => omega
  | succ m =>
    rw [hm, pn_even, tie_pm]
    push_cast
    have h := Rw_pm (show 1 < 2 * ((m : ℝ) + 1) by have := Nat.cast_nonneg (α := ℝ) m; linarith)
    rw [Rw, show 8 * (2 * ((m : ℝ) + 1) + 1 / 2) = 8 * (2 * (m + 1)) + 4 by ring] at h
    exact h

lemma centered_form (hn : Even n) (a : Fin n → ℝ) (b : Fin q → ℝ) (r : ℝ)
    (x : Slice n) (y : Cube q) : form (fun i => a i - r) b x y = form a b x y := by
  simp only [form, lin, sub_mul, sum_sub_distrib, ← mul_sum, slice_sum hn, mul_zero, sub_zero]

lemma form_scale (a : Fin n → ℝ) (b : Fin q → ℝ) (r : ℝ) (x : Slice n) (y : Cube q) :
    form (r • a) (r • b) x y = r * form a b x y := by rw [form, form, lin_smul, lin_smul, mul_add]

def scale (n : ℕ) (U : ℝ) := √(2*(1+2*U/((n:ℝ)-2)))

lemma fourth_pure {n U t : ℝ} (hn : 4 ≤ n)
    (ht : t ≤ 3*U*(n*U/(n-1)) + 3/n*t - 8*U^2/(n-1)) : t ≤ 3*(n*U/(n-1))^2 := by
  have hn' : 0 < n-1 := by linarith
  have hn₀ : 0 < n := by linarith
  have hn₃ : 0 < n-3 := by linarith
  apply le_of_mul_le_mul_left _ hn₃
  have h := mul_le_mul_of_nonneg_left ht hn₀.le
  field_simp at h ⊢
  apply le_of_mul_le_mul_left _ hn₃
  linarith only [mul_le_mul_of_nonneg_right h hn'.le, mul_nonneg hn₀.le (mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg U))]

lemma scale_pos {n : ℕ} (hn : 4 ≤ n) {U : ℝ} (hu : 0 ≤ U) : 0 < scale n U := by
  have h : 0 < (n:ℝ)-2 := by have : (4:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  unfold scale; positivity

lemma scale_sq {n : ℕ} (hn : 4 ≤ n) {U : ℝ} (hu : 0 ≤ U) : scale n U ^ 2 = 2*(1+2*U/((n:ℝ)-2)) := by
  have h : 0 < (n:ℝ)-2 := by have : (4:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  exact sq_sqrt (by positivity)

lemma inverse_alg {n : ℕ} (hn : 4 ≤ n) {U m t M : ℝ} (hu : 0 ≤ U) (hm : m ≤ M)
    (ht : t ≤ scale n U ^ 2*m) :
    t/(scale n U)^3 - 2*((n:ℝ)*U/(n-1)+(1-U))/(scale n U)^2 + m/scale n U ≤
      ((n:ℝ)-1)/n*M^2 - ((n:ℝ)-2)/(2*(n-1)) := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have h₂ : 0 < (n:ℝ)-2 := by linarith
  have h₀ : 0 < (n:ℝ) := by linarith
  have hd := scale_pos hn hu
  have hx : 2*((n:ℝ)*U/(n-1)+(1-U))/(scale n U)^2 =
      (n:ℝ)/(n-1)/(scale n U)^2 + ((n:ℝ)-2)/(2*(n-1)) := by
    have he := scale_sq hn hu
    apply (mul_right_cancel₀ (pow_ne_zero 2 hd.ne'))
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne'), div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne'), he]
    field_simp; ring
  have ht' : t/(scale n U)^3 ≤ m/scale n U := by
    rw [div_le_div_iff₀ (by positivity) hd]
    exact (mul_le_mul_of_nonneg_right ht hd.le).trans (le_of_eq (by ring))
  have hm' := div_le_div_of_nonneg_right hm hd.le
  have hg : 0 ≤ ((n:ℝ)-1)/n*(M-n/(n-1)/scale n U)^2 := by positivity
  have he : ((n:ℝ)-1)/n*(M-n/(n-1)/scale n U)^2 =
      ((n:ℝ)-1)/n*M^2 - 2*M/scale n U + (n:ℝ)/(n-1)/(scale n U)^2 := by field_simp; ring
  rw [he, mul_div_assoc 2 M] at hg
  linarith


lemma trial_order {α τ r t : ℝ} (ha : 0 ≤ α) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (he : α^2 + τ^2 = 1) (hu : r^2 + t^2 = 1) (hl : r ≤ α) : r*τ ≤ α*t := by
  apply (abs_le_of_sq_le_sq' _ (mul_nonneg ha ht)).2
  rw [mul_pow, mul_pow]
  have h := pow_le_pow_left₀ hr hl 2
  linarith [congrArg (fun x => r^2*x) he, congrArg (fun x => α^2*x) hu]

end
end Halfspace.Y
