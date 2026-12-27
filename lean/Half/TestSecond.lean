import Half.TestFrequency

/-! # The covariance integrand by deletion of two cosine factors

Shifting two coefficients by π/2 inserts minus their sign product.
This gives an expression which remains valid at zeros of the cosine.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ}

def phi (b : Fin n → ℝ) := ∏ i, cos (b i)
def deleted (b : Fin n → ℝ) (i j : Fin n) :=
  ∏ l ∈ (univ.erase i).erase j, cos (b l)

lemma phi_eq (b : Fin n → ℝ) : Ex (fun x => cos (lin b x)) = phi b := by
  simpa [phi] using Ex_cos b 0

lemma phi_split (b : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    phi b = cos (b i) * (cos (b j) * deleted b i j) := by
  unfold phi deleted
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _
    (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]

private lemma turn (t : ℝ) (u v : Bool) :
    cos (t + (π/2 * sg u + π/2 * sg v)) = -(sg u * sg v * cos t) := by
  cases u <;> cases v <;> simp only [sg, Bool.false_eq_true, ite_false, ite_true] <;>
    ring_nf <;> simp [cos_sub_pi, cos_add_pi]

lemma phi_pair (b : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    Ex (fun x => sg (x i) * sg (x j) * cos (lin b x)) =
      -(sin (b i) * sin (b j) * deleted b i j) := by
  let a := fun l => (if l = i then π/2 else 0) + (if l = j then π/2 else 0)
  have ha (x : Cube n) : lin a x = π/2 * sg (x i) + π/2 * sg (x j) := by
    simp [lin,a,add_mul,sum_add_distrib]
  have hd : deleted (b+a) i j = deleted b i j := by
    apply prod_congr rfl
    intro l hl
    have hj := (mem_erase.mp hl).1
    have hi := (mem_erase.mp (mem_erase.mp hl).2).1
    simp [a,hi,hj]
  have he := phi_eq (b+a)
  rw [phi_split _ h, hd] at he
  simp only [lin_add, ha, turn, Ex_neg] at he
  simp [a,h,h.symm,cos_add_pi_div_two] at he
  linarith only [he]

def integrand (b v : Fin n → ℝ) := Ex fun x => lin v x ^ 2 * cos (lin b x)

lemma integrand_eq (b v : Fin n → ℝ) :
    integrand b v = dot v v * phi b -
      ∑ i, ∑ j ∈ univ.erase i, v i * sin (b i) * (v j * sin (b j)) * deleted b i j := by
  have he (x : Cube n) : lin v x ^ 2 * cos (lin b x) =
      ∑ i, ∑ j, (v i * v j) * (sg (x i) * sg (x j) * cos (lin b x)) := by
    rw [sq, lin, sum_mul, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  simp only [integrand, he, Ex_sum, Ex_mul_left, dot, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [sg_mul_self, one_mul, phi_eq, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [phi_pair b (mem_erase.mp hj).1.symm]
  ring

theorem second_eq (he : EvenForm k) (v : Fin n → ℝ) :
    tied k (fun x => lin v x ^ 2) =
      normFactor k / π * ∫ t in -(π/2)..π/2, integrand (t • vec k) v := by
  have h := integral_ties he (fun x => lin v x ^ 2) (fun _ => 0)
  simp only [add_zero, cos_zero, mul_one] at h
  simp only [integrand, lin_smul, h, tied]
  field_simp

end
end Halfspace.Two.Test
