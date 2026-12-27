import Half.TwoInterior
import Half.ExtraOne
import Half.ExtraTilt
import Half.ExtraThree

/-! # Maximum two: every contact of the final list and every large block -/
namespace Halfspace.Two.Table
variable {n : ℕ} {k : Fin n → ℤ} {row : ContactRow} {r : ℝ}

theorem extras : Extras where
  one8 := Lone.extra8
  one10 := Lone.extra10
  two4 := FourEven.extra2
  three4 := Three.win
  four4 := FourEven.extra4

theorem all_profiles : Profiles := profiles extras interior

/-- The older radii .60 below mass 64 and .70 from there on. -/
theorem two_weights : TwoWeights := baseline all_profiles

/-- Each block matching a row of the two lists is stable up to the radius
of the row, and so is each block of maximum two and mass at least 162 up
to .70. Signs and any number of zeros are arbitrary. -/
theorem maximum_two (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0) (hr : 0 ≤ r) :
    (∀ row ∈ contacts1 ++ contacts2, Matches k row → r ≤ (row.milli:ℝ)/1000 → Stable k r) ∧
    (162 ≤ mass k → (∀ i, |k i| ≤ 2) → r ≤ 0.7 → Stable k r) :=
  ⟨fun _ hw hk hs => finite all_profiles hd he hr hw hk hs,
    fun hm hk hs => large all_profiles hm he hk hr hs⟩

end Halfspace.Two.Table
