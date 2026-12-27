import Half.TestSecond

/-! # Central and outer forms of the covariance integral -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ}

def tanVec (b : Fin n → ℝ) (i : Fin n) := tan (b i)

lemma central (b v : Fin n → ℝ) (hb : ∀ i, cos (b i) ≠ 0) :
    integrand b v = phi b * (dot v v + ∑ i, (v i * tan (b i))^2 -
      (dot v (tanVec b))^2) := by
  let u := fun i => v i * tan (b i)
  have he (i j : Fin n) (h : i ≠ j) :
      v i * sin (b i) * (v j * sin (b j)) * deleted b i j = phi b * (u i * u j) := by
    rw [phi_split b h]
    unfold u
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
    have hi := hb i
    have hj := hb j
    field_simp
  have hs (i : Fin n) :
      (∑ j ∈ univ.erase i, v i * sin (b i) * (v j * sin (b j)) * deleted b i j) =
      phi b * (u i * dot v (tanVec b) - u i ^ 2) := by
    rw [show dot v (tanVec b) = ∑ j, u j from rfl, sum_congr rfl (fun j hj => he i j (mem_erase.mp hj).1.symm),
      ← mul_sum, ← mul_sum, ← sum_erase_add univ u (mem_univ i)]
    ring
  rw [integrand_eq]
  simp only [hs, ← mul_sum, sum_sub_distrib, ← sum_mul]
  change dot v v * phi b - phi b *
    (dot v (tanVec b) * dot v (tanVec b) - ∑ i, (u i)^2) = _
  unfold u
  ring

lemma outer (b v : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (hv : dot v v = 1)
    (hp : |phi b| ≤ c) (hd : ∀ i j, i ≠ j → |deleted b i j| ≤ c) :
    |integrand b v| ≤ (1 + dot b b) * c := by
  let u := fun i => |v i| * |b i|
  have he (i : Fin n) : |v i * sin (b i)| ≤ u i := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _)
  have hn (i : Fin n) : 0 ≤ u i := by unfold u; positivity
  have hs : (∑ i, u i)^2 ≤ dot b b := by
    have hh := dot_cs (fun i => |v i|) (fun i => |b i|)
    rw [dot_self_eq (fun i => |v i|), dot_self_eq (fun i => |b i|)] at hh
    simp only [sq_abs, ← dot_self_eq, hv, one_mul] at hh
    exact hh
  rw [integrand_eq, hv, one_mul, add_mul, one_mul]
  refine (abs_sub _ _).trans (add_le_add hp ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hc)
  rw [sq, sum_mul, sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
    (fun j _ _ => mul_nonneg (mul_nonneg (hn i) (hn j)) hc))
  apply sum_le_sum
  intro j hj
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (he i) (he j) (abs_nonneg _) (hn i))
    (hd i j (mem_erase.mp hj).1.symm) (abs_nonneg _) (mul_nonneg (hn i) (hn j))

end
end Halfspace.Two.Test
