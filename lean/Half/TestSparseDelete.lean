import Half.TestSparseWindow

/-! # Deleting one factor at the reflected endpoint -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n j : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {S : Finset (Fin n)}
  {a c u x y f g U : ℝ}

lemma erase_factor {i : Fin n} (b : Fin n → ℝ) (hi : i ∈ S) :
    singleCos b i = (∏ l ∈ S.erase i, cos (b l)) * ∏ l ∈ Sᶜ, cos (b l) := by
  have he : univ.erase i = S.erase i ∪ Sᶜ := by
    ext j
    simp only [mem_erase,mem_univ,mem_union,mem_compl]
    by_cases hj : j = i
    · subst j; simp [hi]
    tauto
  rw [singleCos,he,prod_union]
  exact disjoint_left.mpr fun _ hl hh => mem_compl.mp hh (mem_erase.mp hl).2

lemma part_cs {w b : Fin n → ℝ} {K : ℝ} (hv : dot v v = 1) (hk : 0 ≤ K)
    (hb : ∀ i ∈ S, |b i| ≤ K*|w i|) :
    |∑ i ∈ S, v i * b i| ≤ K*√(∑ i ∈ S, w i^2) := by
  have ht := sum_mul_sq_le_sq_mul_sq S v b
  have he := sum_le_sum_of_subset_of_nonneg (f := fun i => v i^2)
    (subset_univ S) (fun _ _ _ => by positivity)
  rw [← dot_self_eq,hv] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_sum]
  refine (ht.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) he)).trans ?_
  exact sum_le_sum fun i hi => by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb i hi) 2

lemma part_single (b : Fin n → ℝ) {i : Fin n} (hi : i ∈ S) :
    |sin (b i)*(∏ j ∈ S.erase i, cos (b j))| ≤
      2.56*exp (-partDist S b/2)*|dpi (b i)| := by
  have he := partial_gaussian b (fun j => dpi (b j)^2) (S.erase i) (fun j => abs_cos_le _)
  have hs : -(∑ j ∈ S.erase i, dpi (b j)^2)/2 = dpi (b i)^2/2 + -partDist S b/2 := by
    unfold partDist
    rw [← add_sum_erase _ _ hi]; ring
  rw [hs,exp_add] at he
  rw [abs_mul,abs_of_nonneg (dpi_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  rw [← mul_assoc,mul_right_comm (2.56:ℝ)]
  exact mul_le_mul_of_nonneg_right (sine_delete _) (exp_pos _).le

lemma weight_limit (hx : 0 ≤ x) (hy : x ≤ y) :
    y*bell y ≤ max 1 x * bell x := by
  rcases le_total y 1 with hh|hh
  · exact mul_le_mul (hh.trans (le_max_left _ _)) (bell_anti hx hy) (bell_pos _).le
      (hx.trans (le_max_right _ _))
  exact bell_weight_anti (le_max_left _ _) (max_le hh hy) |>.trans
    (mul_le_mul_of_nonneg_left (bell_anti hx (le_max_right _ _)) (hx.trans (le_max_right _ _)))

lemma part_derivative (hv : dot v v = 1) (b : Fin n → ℝ)
    (hf : |∏ i ∈ Sᶜ, cos (b i)| ≤ f)
    (hx : 0 ≤ x) (hd : x^2 ≤ partDist S b) :
    |∑ i ∈ S, v i * (sin (b i)*singleCos b i)| ≤
      2.56*f*(max 1 x * bell x) := by
  have hp := (abs_nonneg _).trans hf
  have he (i) (hi : i ∈ S) :
      |sin (b i)*singleCos b i| ≤ 2.56*exp (-partDist S b/2)*f*|dpi (b i)| := by
    rw [erase_factor b hi,← mul_assoc,abs_mul,mul_right_comm _ f]
    exact mul_le_mul (part_single b hi) hf (abs_nonneg _) (by positivity)
  refine (part_cs hv (by positivity) he).trans ?_
  have hn : 0 ≤ partDist S b := by unfold partDist; positivity
  have hm := weight_limit hx ((le_sqrt hx hn).mpr hd)
  rw [bell,sq_sqrt hn] at hm
  change _ * √(partDist S b) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hm hp]

namespace Pick
variable (h : Pick k j a c)
include h

lemma at_end {T : Finset (Fin n)} (hh : T ⊆ h.S) (_hu : 0 ≤ u)
    (hs : SineCap T.card U f) (hx : (a*(√(mass k)*u))^2 ≤ U) :
    |∏ i ∈ T, cos (((π/2-u) • vec k) i)| ≤ f := by
  have hd : 0 ≤ mass k := dot_self_nonneg _
  have he := hs.odd (k := k) (S := T) rfl (fun i hi => h.odd i (hh hi))
    (fun i => u*vec k i) (by
      simp only [mul_pow,← mul_sum]
      rw [mul_pow,mul_pow,sq_sqrt hd] at hx
      have ht := (sum_le_sum_of_subset_of_nonneg hh
        (fun i _ _ => sq_nonneg (vec k i))).trans h.energy
      linarith only [hx,mul_le_mul_of_nonneg_left ht (sq_nonneg u)])
  simp only [Pi.smul_apply,smul_eq_mul,sub_mul]
  exact he

lemma delete (hv : dot v v = 1) (hu : 0 ≤ u) (ht : u ≤ π/12)
    (hs : SineCap j U f) (hs' : SineCap (j-1) U g)
    (hx : (a*(√(mass k)*u))^2 ≤ U)
    (hl : 0 ≤ x) (hd : x^2 ≤ c^2*mass k*u^2) :
    |driftProduct k v (π/2-u)| ≤
      (√(j:ℝ)*g+2.56*f*max 1 x)*bell x := by
  let b := (π/2-u) • vec k
  have he : |∏ i ∈ h.S, cos (b i)| ≤ f := h.at_end (Subset.refl _) hu (h.size.symm ▸ hs) hx
  have hm : x^2 ≤ partDist h.Sᶜ b := hd.trans (h.floor u hu ht)
  have hn (i) (hi : i ∈ h.S) :
      |sin (b i)*singleCos b i| ≤ g*bell x * |(1:ℝ)| := by
    have hh : (h.S.erase i).card = j-1 := by rw [card_erase_of_mem hi,h.size]
    have hg : |∏ l ∈ h.S.erase i, cos (b l)| ≤ g :=
      h.at_end (erase_subset i _) hu (hh.symm ▸ hs') hx
    rw [erase_factor b hi,abs_mul,abs_mul,abs_one,mul_one]
    exact (mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)).trans
      (mul_le_mul hg (part_product hm) (abs_nonneg _) hs'.2.1)
  have ho := part_cs (w := fun _ => 1) hv (mul_nonneg hs'.2.1 (bell_pos x).le) hn
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,h.size] at ho
  have ha := part_derivative hv b (S := h.Sᶜ) (f := f) (by rw [compl_compl]; exact he) hl hm
  rw [drift_sum,← sum_add_sum_compl h.S]
  exact (abs_add_le _ _).trans ((add_le_add ho ha).trans_eq (by ring))

end Pick
end
end Halfspace.Two.Test
