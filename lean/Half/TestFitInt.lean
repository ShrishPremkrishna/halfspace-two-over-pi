import Half.TestAggregates

/-! # Price and retained-weight checks in integer arithmetic -/
namespace Halfspace.Two.Test
open Real Finset
variable {n : ℕ} {k : Fin n → ℤ} {A : Aggregate} {s : ShiftSpec}

def priceGuard (A : Aggregate) (J H m : ℤ) : Bool :=
  decide (0 < J ∧ 0 ≤ H ∧ 0 ≤ m ∧ overSum A m = 0 ∧
    (2000000*(J*m+chargeSum A m))^2 ≤ (3*J*H)^2 * secondSum A)

lemma unit_abs (k : Fin n → ℤ) (i : Fin n) :
    |unitBlock k i| = |vec k i| / √(mass k) := by
  change |(√(mass k))⁻¹ * vec k i| = _
  rw [abs_mul,abs_inv,abs_of_nonneg (sqrt_nonneg _),div_eq_inv_mul]

lemma price_valid (h : Represents A k) (hd : 0 < mass k) {J H m : ℤ}
    (hc : priceGuard A J H m = true) : PriceCap (unitBlock k) J (micro H) := by
  obtain ⟨hj,hh,hm,hb,he⟩ := of_decide_eq_true hc
  have hx : (2000000*((J:ℝ)*m+chargeSum A m))^2 ≤
      (3*(J:ℝ)*H)^2 * secondSum A := by exact_mod_cast he
  rw [h.squares] at hx
  have hy : 2000000*((J:ℝ)*m+chargeSum A m) ≤ 3*J*H*√(mass k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow _ (√(mass k)),sq_sqrt hd.le]
    exact hx
  let q := (m:ℝ)/(3*√(mass k))
  have hs : (∑ i, max 0 (|unitBlock k i|-q)) ≤ (J:ℝ)*(micro H/2-q) := by
    apply le_of_mul_le_mul_right _ (show 0 < 3*√(mass k) by positivity)
    have ht (i : Fin n) : max 0 (|unitBlock k i|-q) * (3*√(mass k)) =
        max 0 (3*|vec k i|-(m:ℝ)) := by
      rw [max_mul_of_nonneg _ _ (by positivity),zero_mul,unit_abs]
      congr 1
      unfold q
      field_simp
    rw [sum_mul]
    simp only [ht,← h.charges hm]
    unfold q micro
    field_simp
    linarith only [hy]
  refine ⟨q,by unfold q; positivity,?_,?_,hs⟩
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((sum_nonneg fun _ _ => le_max_left _ _).trans hs) (by positivity))
  intro i
  rw [unit_abs]
  unfold q
  field_simp
  exact h.cap hm hb i

def retainGuard (A : Aggregate) (W : ℤ) : Bool :=
  decide (100 ≤ secondSum A ∧ W^2*secondSum A ≤ 1000000000000*onesSum A)

lemma retain_valid (h : Represents A k) {W : ℤ} (hc : retainGuard A W = true) :
    0 < mass k ∧ 7 ≤ endpointX k ∧
    Nonempty (Retained (unitBlock k) (micro W) (endpointX k)) := by
  obtain ⟨hd,hw⟩ := of_decide_eq_true hc
  have hd' : 100 ≤ (secondSum A:ℝ) := by exact_mod_cast hd
  have hw' : (W:ℝ)^2*secondSum A ≤ 1000000000000*onesSum A := by exact_mod_cast hw
  rw [h.squares] at hd' hw'
  rw [h.ones] at hw'
  have hp : 0 < mass k := by linarith
  let S := univ.filter fun i => (k i).natAbs = 1
  have he (i) (hi : i ∈ S) : |unitBlock k i| = 1/√(mass k) := by
    have ha := (mem_filter.mp hi).2
    rw [unit_abs,show |vec k i| = 1 by simpa [vec] using
      (show ((k i).natAbs:ℝ) = 1 by exact_mod_cast ha)]
  refine ⟨hp,?_,⟨S,?_,?_⟩⟩
  · have hs : 10 ≤ √(mass k) := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
    unfold endpointX
    nlinarith only [hs,pi_gt_three]
  · have hf (i) (hi : i ∈ S) : unitBlock k i ^ 2 = 1/mass k := by
      rw [← sq_abs,he i hi,div_pow,sq_sqrt hp.le,one_pow]
    rw [sum_congr rfl hf,sum_const,nsmul_eq_mul]
    unfold micro S
    field_simp
    linarith only [hw']
  · intro i hi
    rw [he i hi,endpointX]
    field_simp
    exact le_rfl

def fitGuard (A : Aggregate) (s : ShiftSpec) (m v : ℤ) : Bool :=
  retainGuard A s.W && priceGuard A 2 s.H m &&
    (decide (s.H ≤ s.V) || priceGuard A 4 s.V v)

lemma fit_valid (h : Represents A k) {m v : ℤ} (hc : fitGuard A s m v = true) :
    0 < mass k ∧ Fits k s := by
  simp only [fitGuard,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hr,hp⟩,hv⟩ := hc
  obtain ⟨hd,hx,hw⟩ := retain_valid h hr
  have hh : PriceCap (unitBlock k) 2 (micro s.H) := by simpa using price_valid h hd hp
  refine ⟨hd,hx,hw,hh,?_⟩
  rcases hv with hv|hv
  · exact hh.mono (by norm_num) (by unfold micro; gcongr) (by norm_num)
  simpa using price_valid h hd hv

end Halfspace.Two.Test
