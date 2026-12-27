import Half.TestZeroTail

/-! # Blocks with no odd coordinates

With a tie the half block has even total and one quarter the mass and
ratio. Without a tie the combined kernel alone pays for the endpoint.
-/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R : ℝ}

lemma SparseData.few_strict (h : SparseData k R 400 2) (hn : Strict (vec k)) :
    Stable k 0.70 := by
  have hp := h.pos
  have hq : odds k ≤ 6 := by exact_mod_cast (show (odds k:ℝ) ≤ 6 by linarith only [h.few])
  have hl : 3.985 ≤ R := h.lower (by norm_num) (by norm_num)
  have ht : Physical k 0.027 := physical_six (by linarith only [h.cutoff]) hq
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi hp.le))
  have hg := h.sparse_mean ht (by norm_num : (0:ℝ) ≤ 1.027) (by norm_num) (by norm_num)
    (zero_mean_tail h.cutoff h.even) (h.central_mean (by norm_num) (by norm_num))
  have hm := combined_lower (by linarith only [h.large]) h.even 1.027
  rw [prob_zero hn] at hm
  have he := norm_pos hp
  refine of_drift (Y := -0.85/normFactor k) hp (by norm_num) le_rfl
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) he.le) ?_ ?_
  · apply lt_of_mul_lt_mul_left _ he.le
    refine (target_upper hp 0.70).trans_lt ?_
    rw [mul_add,mul_left_comm (normFactor k),mul_div_cancel₀ _ he.ne']
    linarith only [hg,hm,hl]
  intro v ho hv
  have hd : √(mass k)*|∫ t in (0:ℝ)..0.4, driftIntegrand k v t| ≤
      (0.218+0.052+0.0045)*area := by
    apply h.central_cost (W := 4.015) (s := 0.106) (c := 0.945) h.hi _ _ _ _ _ _ _ _ _ _ ho hv
    all_goals norm_num
  have ha := h.sparse_drift ht hv (by norm_num) (zero_drift_tail h.cutoff h.even hv) hd
  rw [(drift_inversion h.even v).normalize] at ha
  rw [div_le_iff₀ he,mul_comm]
  linarith only [ha]

def halfBlock (k : Fin n → ℤ) (i : Fin n) := k i / 2

lemma zero_even (hq : odds k = 0) (i : Fin n) : k i = 2*halfBlock k i := by
  have hh : k i%2 ≠ 1 := by
    intro hi
    have he : i ∈ univ.filter (fun i => k i%2 = 1) := mem_filter.mpr ⟨mem_univ i,hi⟩
    unfold odds at hq
    rw [card_eq_zero.mp hq] at he
    exact notMem_empty _ he
  unfold halfBlock
  omega

lemma half_vec (hq : odds k = 0) : vec k = (2:ℝ) • vec (halfBlock k) := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  unfold vec
  exact_mod_cast zero_even hq i

lemma half_mass (hq : odds k = 0) : mass k = 4*mass (halfBlock k) := by
  rw [mass,half_vec hq,dot_smul_left,dot_smul_right]
  unfold mass
  ring

lemma half_ratio (hq : odds k = 0) (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) :
    ∑ i, vec (halfBlock k) i ^ 4 ≤ 2*mass (halfBlock k) := by
  rw [half_vec hq,half_mass hq] at hr
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum] at hr
  linarith only [hr]

lemma signed_parity (l : Fin n → ℤ) (x : Cube n) :
    ∃ j : ℤ, lin (vec l) x = ((∑ i, l i):ℤ) + 2*(j:ℝ) := by
  refine ⟨∑ i, if x i then 0 else -l i,?_⟩
  simp only [lin,vec,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_neg,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases x i <;> simp [sg]; ring

lemma even_of_total (l : Fin n → ℤ) (he : (∑ i, l i)%2 = 0) : EvenForm l := by
  intro x
  obtain ⟨j,hj⟩ := signed_parity l x
  let z := (∑ i, l i)/2
  have hz : (((∑ i, l i):ℤ):ℝ) = 2*(z:ℝ) := by
    exact_mod_cast (show (∑ i, l i) = 2*z by unfold z; omega)
  refine ⟨z+j,?_⟩
  rw [hj,hz,Int.cast_add]; ring

lemma total_of_tie {l : Fin n → ℤ} {x : Cube n} (hx : lin (vec l) x = 0) :
    (∑ i, l i)%2 = 0 := by
  obtain ⟨j,hj⟩ := signed_parity l x
  have he : (∑ i, l i) + 2*j = 0 := by
    exact_mod_cast (show ((∑ i, l i):ℤ) + 2*(j:ℝ) = 0 by linarith)
  omega

lemma no_odd_strict (he : EvenForm k) (hd : 400 ≤ mass k) (hq : odds k = 0)
    (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) (hn : Strict (vec k)) : Stable k 0.70 := by
  have hp : 0 < mass k := by linarith
  have hlo : 1 ≤ ratio k := by
    rw [ratio,le_div_iff₀ hp]
    linarith only [ratio_sparse k,hp,show (odds k:ℝ) = 0 by exact_mod_cast hq]
  have h : SparseData k (ratio k) 400 2 :=
    ⟨⟨by linarith,he,(div_mul_cancel₀ _ hp.ne').symm,hlo,(div_le_iff₀ hp).mpr hr⟩,
      hd,by norm_num,by simp [hq]⟩
  exact h.few_strict hn

theorem uniform_zero_odd (he : EvenForm k) (hd : 400 ≤ mass k) (hq : odds k = 0)
    (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k)
    (hn : (∑ i, halfBlock k i)%2 ≠ 0) : Stable k 0.70 := by
  apply no_odd_strict he hd hq hr
  intro x hx
  rw [half_vec hq,lin_smul] at hx
  exact hn (total_of_tie (l := halfBlock k) (x := x) (by linarith only [hx]))

lemma stable_half (hq : odds k = 0) (h : Stable (halfBlock k) 0.35) : Stable k 0.70 := by
  intro w ho hw hf
  rw [half_vec hq,dot_smul_left] at ho
  have he : (0.5:ℝ) • (vec k+w) = vec (halfBlock k)+(0.5:ℝ) • w := by
    rw [half_vec hq,smul_add,smul_smul,show (0.5:ℝ)*2 = 1 by norm_num,one_smul]
  rw [← W_smul _ (by norm_num : (0:ℝ) < 0.5),he]
  apply h
  · rw [dot_smul_right]; linarith only [ho]
  · rw [dot_smul_left,dot_smul_right]; linarith only [hw]
  rw [← he]
  intro x
  rw [lin_smul]
  exact mul_ne_zero (by norm_num) (hf x)

/-- Reduction for use in strong induction on mass. Only even-total half
blocks of ratio at most two call the induction hypothesis. -/
theorem uniform_zero (he : EvenForm k) (hd : 400 ≤ mass k) (hq : odds k = 0)
    (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k)
    (ih : ∀ l : Fin n → ℤ, 100 ≤ mass l → 4*mass l = mass k → mass l < mass k →
      (∑ i, l i)%2 = 0 → (∑ i, vec l i ^ 4) ≤ 2*mass l → Stable l 0.35) :
    Stable k 0.70 := by
  by_cases hh : (∑ i, halfBlock k i)%2 = 0
  · have hm := half_mass hq
    exact stable_half hq (ih _ (by linarith only [hd,hm]) hm.symm (by linarith only [hd,hm])
      hh (half_ratio hq hr))
  exact uniform_zero_odd he hd hq hr hh

end
end Halfspace.Two.Test
