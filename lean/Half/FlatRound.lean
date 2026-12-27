import Half.YdRound
import Half.YcBounds

namespace Halfspace.Y
open Matching Real Finset

/-- A deficient slice moment forces proximity to a projected half-integer vector. -/
theorem phase_round {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ} (hn : 12 ≤ n)
    (he : Even n) (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1)
    (hw : Deficit a b (√0.51)) :
    let d := scale n (dot a a)
    ∃ (l : Fin n → ℤ) (k : Fin q → ℤ),
      let u := fun i => a i/d - ((l i : ℝ) - (∑ j, (l j : ℝ))/n)/2
      let v := fun i => b i/d - (k i : ℝ)/2
      dot u u + dot v v < 1/16 := by
  intro d
  have hp : 1-0.2834 ≤ E (fun x y => cos (form ((2*π/d) • a) ((2*π/d) • b) x y)) := by
    simp only [form_scale]
    exact large_phase hn he ha hv hw
  obtain ⟨t,ht⟩ := shift_energy hn he _ _ hp
  obtain ⟨l,hl⟩ := round_shift a d t ha hn
  obtain ⟨k,hk⟩ := round_energy b d 0
  simp only [zero_div,sub_zero] at hk
  simp only [Pi.smul_apply,smul_eq_mul] at ht
  refine ⟨l,k,?_⟩
  intro u v
  change 16 * dot u u ≤ _ at hl
  rw [dot_self_eq v]
  linarith! only [hl,hk,ht]

end Halfspace.Y
