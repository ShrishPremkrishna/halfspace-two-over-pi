import Half.TestSym

/-! # Integer checks of weighted row margins

All rows can use the same positive denominator for Q. The row weights
have no denominator, since only their ratios enter the proof. -/
namespace Halfspace.Two.Test
open Finset Real
variable {n : ℕ}

abbrev Weights (n : ℕ) := Fin n → Fin n → ℕ
abbrev Gram (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℤ

def charge (a : Weights n) (q : Gram n) (i j l s : Fin n) : ℤ :=
  if (i = l ∧ j = s) ∨ (i = s ∧ j = l) then q i j l s * a i j
  else -|q i j l s| * a l s

def margin (a : Weights n) (q : Gram n) (i j : Fin n) : ℤ :=
  ∑ l, ∑ s, charge a q i j l s

def checkRows (a : Weights n) (q : Gram n) : Bool :=
  decide (∀ i j, 0 < a i j ∧ (∀ l s, q i j l s = q l s i j) ∧
    (if i = j then 1 else 0 : ℤ) ≤ margin a q i j)

noncomputable section

def weightReal (a : Weights n) : Mat n := fun i j => a i j
def gramReal (q : Gram n) (z : ℝ) : Four n := fun i j l s => q i j l s / z

variable {z : ℝ} {a : Weights n} {q : Gram n}

lemma margin_eq (hz : 0 < z) {i j : Fin n} (ha : 0 < a i j) :
    (margin a q i j : ℝ) =
      (∑ l, ∑ s, pay (weightReal a) (gramReal q z) i j l s) * ((a i j : ℝ) * z) := by
  simp only [margin, Int.cast_sum, sum_mul]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro s _
  unfold pay charge weightReal gramReal
  split
  · push_cast
    field_simp
  · push_cast
    rw [abs_div, abs_of_pos hz]
    field_simp

lemma rows_of_check (hz : 0 < z) (hc : checkRows a q = true) :
    (∀ i j, 0 < weightReal a i j) ∧
    (∀ i j l s, gramReal q z i j l s = gramReal q z l s i j) ∧
    (∀ i j, 0 ≤ ∑ l, ∑ s, pay (weightReal a) (gramReal q z) i j l s) ∧
    (∀ i, 0 < ∑ l, ∑ s, pay (weightReal a) (gramReal q z) i i l s) := by
  have h := of_decide_eq_true hc
  refine ⟨fun i j => Nat.cast_pos.mpr (h i j).1, fun i j l s => ?_, fun i j => ?_, fun i => ?_⟩
  · rw [gramReal, gramReal, (h i j).2.1 l s]
  · obtain ⟨hp, _, hm⟩ := h i j
    have hm' : 0 ≤ (margin a q i j : ℝ) := by
      exact_mod_cast (show (0:ℤ) ≤ margin a q i j by split at hm <;> omega)
    rw [margin_eq hz hp] at hm'
    exact nonneg_of_mul_nonneg_left hm' (by positivity)
  · obtain ⟨hp, _, hm⟩ := h i i
    simp only [ite_true] at hm
    have hm' : 0 < (margin a q i i : ℝ) :=
      Int.cast_pos.mpr (show (0:ℤ) < margin a q i i by omega)
    rw [margin_eq hz hp] at hm'
    exact pos_of_mul_pos_left hm' (by positivity)

/-- Check the integer row part of a direct certificate. The coefficient
identity and the scalar threshold remain separate hypotheses. -/
theorem stable_of_rows {k : Fin n → ℤ} {r t g h u b : ℝ}
    {f : Cube n → ℝ} {d : Fin n → ℝ} {R : Three n}
    (hd : 0 < mass k) (hp : 0 < prob k) (hr : 0 ≤ r) (ht : r ≤ t)
    (hs : √((mass k + t^2)*(2/Real.pi)) < F (vec k) + t*(prob k*g))
    (hh : 0 < h) (hu : 0 < u) (hb : b ≤ 1) (hf : ∀ x, |f x| ≤ b)
    (hdr : ∀ v, dot (vec k) v = 0 → dot d v = drift k v / prob k - aux k f v)
    (hz : 0 < z) (hc : checkRows a q = true)
    (he : sym (gramReal q z) =
      sym (directTensor k g u h (coeff b h) d + shift (vec k) R)) : Stable k r := by
  apply stable hd hp hr ht hs hh hu hb hf
  intro v ho hv
  rw [← hdr v ho]
  obtain ⟨ha, hq, hn, hdiag⟩ := rows_of_check hz hc
  exact quartic_of_rows v he ha hq hn hdiag ho hv

end
end Halfspace.Two.Test
