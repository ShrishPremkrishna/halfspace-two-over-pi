import Half.TestSparseSine

/-! # Retain selected odds, and charge the discarded energy to the fourth moment -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n j : ℕ} {k : Fin n → ℤ} {R D Q W a c l p u : ℝ}

structure OddPrice (l p : ℝ) : Prop where
  nonneg : 0 ≤ l
  large : 1 ≤ 60*l
  one : 1 ≤ p
  three : 9 ≤ 48*l+p
  five : 25 ≤ 528*l+p
  seven : 49 ≤ 2208*l+p

lemma OddPrice.bound (h : OddPrice l p) (m : ℤ) (hm : m%2 = 1) :
    (m:ℝ)^2 ≤ l*defect4 m+p := by
  have he : |(m:ℝ)| = (m.natAbs:ℝ) := by simp
  rw [defect4,ite_eq_left hm,← Even.pow_abs (by decide : Even (4:ℕ)),← sq_abs (m:ℝ),he]
  rcases (show m.natAbs = 1 ∨ m.natAbs = 3 ∨ m.natAbs = 5 ∨ m.natAbs = 7 ∨
      9 ≤ m.natAbs by omega) with hj|hj|hj|hj|hj
  · rw [hj]; norm_num; linarith only [h.one]
  · rw [hj]; norm_num; linarith only [h.three]
  · rw [hj]; norm_num; linarith only [h.five]
  · rw [hj]; norm_num; linarith only [h.seven]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9)
    (show (9:ℝ) ≤ m.natAbs by exact_mod_cast hj) 2
  linarith only [h.one,h.nonneg,mul_nonneg h.nonneg (sq_nonneg (m.natAbs:ℝ)),mul_le_mul_of_nonneg_right h.large (sq_nonneg (m.natAbs:ℝ)),
    mul_le_mul_of_nonneg_right hs (mul_nonneg h.nonneg (sq_nonneg (m.natAbs:ℝ)))]

lemma OddPrice.other (h : OddPrice l p) (m : ℤ) (hm : m%2 = 1 → 1 ≤ 21*l)
    (hu : 0 ≤ u) (ht : u ≤ π/12) :
    ((m:ℝ)^2-l*defect4 m)*u^2 ≤ dpi ((π/2-u)*m)^2 := by
  by_cases hb : (m:ℝ)^2 ≤ l*defect4 m
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (sq_nonneg _)).trans (sq_nonneg _)
  have hc (b : ℕ) (he : 1 ≤ ((b:ℝ)^2-4)*l) : m.natAbs < b := by
    apply within_nat
    by_contra! hn
    have hi := mul_le_mul_of_nonneg_right (sub_le_sub_right hn 4) h.nonneg
    have hh := mul_le_mul_of_nonneg_right (he.trans hi) (sq_nonneg (m:ℝ))
    apply hb
    unfold defect4
    split <;> linarith only [hh,h.nonneg]
  have he : |(m:ℝ)| ≤ 6 := by
    have hh : m.natAbs < 8 := hc 8 (by norm_num; linarith only [h.large])
    have ho (hi : m%2 = 1) : m.natAbs < 5 := hc 5 (by norm_num; linarith only [hm hi])
    simpa using (show (m.natAbs:ℝ) ≤ 6 by exact_mod_cast (show m.natAbs ≤ 6 by omega))
  have hh (hi : m%2 = 1) : |(m:ℝ)| ≤ 3 := by
    have h₀ : m.natAbs < 5 := hc 5 (by norm_num; linarith only [hm hi])
    simpa using (show (m.natAbs:ℝ) ≤ 3 by exact_mod_cast (show m.natAbs ≤ 3 by omega))
  have hd := (dpi_reflect m hu).2
    (by linarith only [ht,mul_le_mul_of_nonneg_left he hu])
    (fun hi => by linarith only [ht,mul_le_mul_of_nonneg_left (hh hi) hu])
  have hx := pow_le_pow_left₀ (by positivity) hd 2
  rw [mul_pow,sq_abs] at hx
  linarith only [hx,mul_nonneg (mul_nonneg h.nonneg (defect4_nonneg m)) (sq_nonneg u)]

def partDist (S : Finset (Fin n)) (b : Fin n → ℝ) := ∑ i ∈ S, dpi (b i)^2

structure Pick (k : Fin n → ℤ) (j : ℕ) (a c : ℝ) where
  S : Finset (Fin n)
  size : S.card = j
  odd : ∀ i ∈ S, k i%2 = 1
  energy : ∑ i ∈ S, vec k i^2 ≤ a^2*mass k
  floor : ∀ u : ℝ, 0 ≤ u → u ≤ π/12 →
    c^2*mass k*u^2 ≤ partDist Sᶜ ((π/2-u) • vec k)

lemma SparseData.pick (h : SparseData k R D Q) (hj : j ≤ odds k) (hp : OddPrice l p)
    (ht : j = odds k ∨ 1 ≤ 21*l) (hw : (R-4)*D+3*Q ≤ W*D)
    (ha : l*W*D+j*p ≤ a^2*D) (hc : a^2+c^2 ≤ 1) :
    Nonempty (Pick k j a c) := by
  obtain ⟨S,ho,hs⟩ := exists_subset_card_eq
    (show j ≤ (univ.filter fun i => k i%2 = 1).card from hj)
  have hodd : ∀ i ∈ S, k i%2 = 1 := fun i hi => (mem_filter.mp (ho hi)).2
  have he := sum_le_sum (s := S) fun i hi => hp.bound (k i) (hodd i hi)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hs] at he
  change ∑ i ∈ S, vec k i ^ 2 ≤ _ at he
  have hd : 0 < D := by linarith only [h.minD]
  have h₁ : l*(∑ i, defect4 (k i))+j*p ≤ a^2*mass k := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_right ha h.pos.le,
      mul_le_mul_of_nonneg_right h.cutoff (mul_nonneg (Nat.cast_nonneg j)
        (by linarith only [hp.one] : 0 ≤ p)),
      mul_le_mul_of_nonneg_left (h.weight_budget hw) (mul_nonneg hp.nonneg hd.le)]
  have h₂ := sum_add_sum_compl S (fun i => defect4 (k i))
  refine ⟨S,hs,hodd,?_,?_⟩
  · exact he.trans (le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => defect4_nonneg (k i)))
        hp.nonneg) _) h₁)
  intro u hu hu'
  have hy (i) (hi : i ∈ Sᶜ) : k i%2 = 1 → 1 ≤ 21*l := by
    intro hki
    rcases ht with ht|ht
    · have hh := eq_of_subset_of_card_le ho (by rw [hs,ht]; exact le_rfl)
      exact False.elim ((mem_compl.mp hi) (hh.symm ▸ mem_filter.mpr ⟨mem_univ _,hki⟩))
    exact ht
  have hz := sum_le_sum (s := Sᶜ) fun i hi => hp.other (k i) (hy i hi) hu hu'
  rw [← sum_mul,sum_sub_distrib,← mul_sum] at hz
  refine le_trans ?_ hz
  have h₃ := sum_add_sum_compl S (fun i => vec k i ^ 2)
  rw [← dot_self_eq,← show mass k = dot (vec k) (vec k) from rfl] at h₃
  rw [← h₂] at h₁
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold vec at he h₃
  linarith only [h₁,h₃,he,mul_le_mul_of_nonneg_right hc h.pos.le]

end
end Halfspace.Two.Test
