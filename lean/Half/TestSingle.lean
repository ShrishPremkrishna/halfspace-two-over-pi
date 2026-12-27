import Half.TestUniform
import Half.TestLattice

/-! # Single deletion for the strict drift -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ}

def singleCos (b : Fin n → ℝ) (i : Fin n) :=
  ∏ l ∈ univ.erase i, cos (b l)

lemma single_split (b : Fin n → ℝ) (i : Fin n) : phi b = cos (b i)*singleCos b i :=
  (mul_prod_erase _ _ (mem_univ i)).symm

private lemma turn_one (t : ℝ) (u : Bool) :
    cos (t + π/2 * sg u) = -(sg u * sin t) := by
  cases u <;> simp [sg,cos_sub_pi_div_two,cos_add_pi_div_two,← sub_eq_add_neg]

lemma phi_single (b : Fin n → ℝ) (i : Fin n) :
    Ex (fun x => sg (x i)*sin (lin b x)) = sin (b i)*singleCos b i := by
  let a := fun j => if j = i then π/2 else 0
  have ha (x : Cube n) : lin a x = π/2 * sg (x i) := by simp [lin,a]
  have hd : singleCos (b+a) i = singleCos b i := by
    apply prod_congr rfl
    intro l hl
    simp [a,(mem_erase.mp hl).1]
  have he := phi_eq (b+a)
  rw [single_split _ i,hd] at he
  simp only [lin_add,ha,turn_one,Ex_neg] at he
  simpa [a,cos_add_pi_div_two] using he

lemma drift_sum (k : Fin n → ℤ) (v : Fin n → ℝ) (t : ℝ) :
    driftProduct k v t =
      ∑ i, v i * (sin (t*vec k i)*singleCos (t • vec k) i) := by
  have h (x : Cube n) : lin v x * sin (t*lin (vec k) x) =
      ∑ i, v i * (sg (x i) * sin (lin (t • vec k) x)) := by
    rw [lin_smul,lin,sum_mul]
    simp only [mul_assoc]
  simp only [driftProduct,h,Ex_sum,Ex_mul_left,phi_single,Pi.smul_apply,smul_eq_mul]

lemma single_bound {b r : Fin n → ℝ} (i : Fin n)
    (hr : ∀ j, |cos (b j)| ≤ exp (-(r j)/2)) :
    |singleCos b i| ≤ exp ((r i - ∑ j, r j)/2) := by
  rw [← add_sum_erase _ r (mem_univ i),sub_add_cancel_left]
  exact partial_gaussian b r _ hr

lemma cs_major {u w : Fin n → ℝ} {C : ℝ} (hv : dot v v = 1)
    (hC : 0 ≤ C) (hu : ∀ i, |u i| ≤ C*|w i|) :
    |∑ i, v i * u i| ≤ C * √(∑ i, w i ^ 2) := by
  have he := dot_cs v u
  rw [hv,one_mul,dot_self_eq] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_sum]
  refine he.trans (sum_le_sum fun i _ => ?_)
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu i) 2

lemma sin_distance (t : ℝ) : |sin t| ≤ dpi t := by
  have h : |sin (dpi t)| = |sin t| := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [sq_abs,sq_abs,sin_sq_eq_half_sub, sin_sq_eq_half_sub]
    rw [cos_two_mul,cos_two_mul,← abs_cos_dpi,sq_abs]
  rw [← h]
  simpa only [abs_of_nonneg (dpi_nonneg t)] using (abs_sin_le_abs (x := dpi t))

lemma drift_distance (hv : dot v v = 1) (k : Fin n → ℤ) (t : ℝ) :
    |driftProduct k v t| ≤ exp ((π/2)^2/2) * exp (-(distanceSq (t • vec k))/2) *
      √(distanceSq (t • vec k)) := by
  rw [drift_sum,distance_eq]
  refine cs_major (w := fun i => dpi ((t • vec k) i)) hv (by positivity) ?_
  intro i
  rw [abs_mul,mul_comm _ |dpi _|,abs_of_nonneg (dpi_nonneg _)]
  refine mul_le_mul (sin_distance _) ?_ (abs_nonneg _) (dpi_nonneg _)
  rw [← exp_add]
  refine (single_bound (r := fun i => dpi ((t • vec k) i)^2) i
    (fun j => abs_cos_le _)).trans (exp_le_exp.mpr ?_)
  linarith only [pow_le_pow_left₀ (dpi_nonneg ((t • vec k) i)) (dpi_le _) 2]

end
end Halfspace.Two.Test
