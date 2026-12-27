import Half.LoneWin
import Half.LightWin

/-! # Remaining cases of the maximum-two theorem -/
namespace Halfspace.Two

theorem mixed_one_all {m : ℕ} (hm : 2 ≤ m) (he : Even m) : MixedWin 1 m := by
  rcases hm.eq_or_lt with h|h
  · subst m; exact mixed_two_lights (by decide)
  exact mixed_one (by obtain ⟨k,hk⟩ := he; omega) he

theorem two_of_remaining (win : ∀ h m : ℕ, 2 ≤ h → 4 ≤ m → Even m → MixedWin h m) :
    TwoWeights := by
  apply two_of_mixed
  intro h m hh hm he
  by_cases h1 : h = 1
  · subst h; exact mixed_one_all hm he
  by_cases h2 : m = 2
  · subst m; exact mixed_two_lights hh
  exact win h m (by omega) (by obtain ⟨k,hk⟩ := he; omega) he

end Halfspace.Two
