import Half.Final

namespace Halfspace
open Real

theorem halfspace :
    ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
      let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
      2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 :=
  weight_gt_two_div_pi

end Halfspace
