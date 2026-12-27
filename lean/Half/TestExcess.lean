import Half.TestLowData

/-! # Threshold prices from the fourth-moment excess

The tangent to x⁴ − x² at p has a zero q in [3p/4,p]. It bounds
the total charge above q, giving prices for all integer coordinates
at once, including merged pairs.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p q J H : ℝ}

def threshCost (q x : ℝ) := max 0 (|x|-q)

structure Budget (k : Fin n → ℤ) (J p q : ℝ) : Prop where
  pos : 0 < p
  lower : 3*p/4 ≤ q
  upper : q ≤ p
  total : (∑ i, threshCost q (vec k i)) ≤ J*(p-q)

lemma tangent_budget (hp : 1 ≤ p)
    (hl : (∑ i, vec k i ^ 4)-mass k ≤ J*(p^4-p^2)) : ∃ q, Budget k J p q := by
  let r := 4*p^3-2*p
  have hh : 1 ≤ p^2 := by nlinarith
  have hr : 0 < r := by unfold r; nlinarith only [hp,mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ p)]
  let q := p-(p^4-p^2)/r
  have he : r*(p-q) = p^4-p^2 := by unfold q; rw [sub_sub_cancel,mul_div_cancel₀ _ hr.ne']
  refine ⟨q,by linarith,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hr
    unfold r at *
    linarith only [he,sq_nonneg p]
  · apply le_of_mul_le_mul_left _ hr
    linarith only [he,mul_le_mul_of_nonneg_left hh (sq_nonneg p)]
  have h (i : Fin n) : r * threshCost q (vec k i) ≤ vec k i ^ 4-vec k i ^ 2 := by
    unfold threshCost
    rw [mul_max_of_nonneg _ _ hr.le,mul_zero]
    refine max_le (sub_nonneg.mpr (int_sq_gap (k i))) ?_
    rw [← Even.pow_abs (by decide : Even (4:ℕ)),← sq_abs (vec k i)]
    generalize |vec k i| = x
    have hs : 0 ≤ (x-p)^2 * ((x+p)^2 + (2*p^2-1)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (by linarith))
    unfold r at *
    linarith only [hs,he]
  apply le_of_mul_le_mul_left _ hr
  rw [mul_sum,mul_left_comm r J,he]
  refine (sum_le_sum (s := univ) fun i _ => h i).trans ?_
  rw [sum_sub_distrib,← dot_self_eq]
  exact hl

lemma Budget.max (h : Budget k J p q) (hj : J ≤ 4) (i : Fin n) : |vec k i| ≤ 3*q := by
  have he := (single_le_sum (f := fun j => threshCost q (vec k j))
    (fun _ _ => le_max_left _ _) (mem_univ i)).trans h.total
  have hc := (le_max_right _ _).trans he
  linarith only [hc,mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr h.upper),h.lower,h.pos]

lemma Budget.two (h : Budget k 2 p q) {i j : Fin n} (hne : i ≠ j) :
    |vec k i|+|vec k j| ≤ 2*p := by
  have hs := h.total
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _
    (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)] at hs
  have hn : 0 ≤ ∑ a ∈ (univ.erase i).erase j, threshCost q (vec k a) :=
    sum_nonneg fun _ _ => le_max_left _ _
  unfold threshCost at *
  linarith only [hs,hn,le_max_right (0:ℝ) (|vec k i|-q),le_max_right (0:ℝ) (|vec k j|-q)]

lemma raw_price (hd : 0 < mass k) (hq : 0 ≤ q) (hj : 0 < J)
    (hb : ∀ i, |vec k i| ≤ 3*q) (he : ∑ i, threshCost q (vec k i) ≤ J*(H*√(mass k)/2-q)) :
    PriceCap (unitBlock k) J H := by
  have hs := sqrt_pos.mpr hd
  have hu : q ≤ H*√(mass k)/2 := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((sum_nonneg fun _ _ => le_max_left _ _).trans he) hj)
  refine ⟨q/√(mass k),by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ hs]
    linarith only [hu]
  · intro i
    rw [unit_abs,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hb i) hs.le
  have h₁ (i : Fin n) : max 0 (|unitBlock k i|-q/√(mass k)) * √(mass k) =
      threshCost q (vec k i) := by
    rw [unit_abs,max_mul_of_nonneg _ _ hs.le,zero_mul,← sub_div,div_mul_cancel₀ _ hs.ne']
    rfl
  apply le_of_mul_le_mul_right _ hs
  rw [sum_mul]
  simp only [h₁]
  refine he.trans_eq ?_
  field_simp

lemma Budget.price (h : Budget k J p q) (hd : 0 < mass k) (hj : 0 < J) (hu : J ≤ 4)
    (hh : 2*p ≤ H*√(mass k)) : PriceCap (unitBlock k) J H :=
  raw_price hd (by linarith only [h.lower,h.pos]) hj (h.max hu) (h.total.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hh]) hj.le))

end
end Halfspace.Two.Test
