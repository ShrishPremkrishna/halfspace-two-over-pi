import Half.ListBatch

/-! # Discharging the halving premise from Table.maximum_two

Only the finite part of the maximum-two theorem is used. Taking that
part as an argument keeps the two certificate builds independent. -/
namespace Halfspace.Two.Test
open Finset

def TwoInput : Prop :=
  ∀ {n : ℕ} {k : Fin n → ℤ} {r : ℝ}, 0 < mass k → (∑ i, k i) % 2 = 0 → 0 ≤ r →
    ∀ row ∈ contacts1 ++ contacts2, Two.Matches k row → r ≤ (row.milli:ℝ)/1000 → Stable k r

def rowShape (r : ContactRow) : Bool :=
  let g := rowGroups r
  decide (0 < energy g ∧ total g = 2 * center g)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem two_shapes : contacts2.all rowShape = true := by decide +kernel

theorem twos_of_input (h : TwoInput) : RowsStable contacts2 := by
  intro r hr n k hk
  have hw := matches_row hk
  let w := fun i => (k i).natAbs
  obtain ⟨hd,he⟩ := of_decide_eq_true (List.all_eq_true.mp two_shapes r hr)
  have hd' : 0 < mass (block w) := by rw [hw.energy_eq]; exact_mod_cast hd
  have he' : (∑ i, block w i) % 2 = 0 := by
    have hh : ∑ i, block w i = 2 * ((center (rowGroups r)):ℤ) := by
      unfold block w
      exact_mod_cast hw.total.trans he
    rw [hh]; omega
  have hk' : Two.Matches (block w) r := by
    have hc (j : ℕ) : multiplicity (block w) j = multiplicity k j := by
      unfold multiplicity
      congr 1
    unfold Two.Matches
    simp only [hc]
    exact ⟨fun i => by simpa only [block,w,Int.natAbs_natCast] using hk.1 i,hk.2⟩
  exact reflect_stable (h hd' he' (by positivity) r (List.mem_append_right _ hr) hk' le_rfl)

end Halfspace.Two.Test
