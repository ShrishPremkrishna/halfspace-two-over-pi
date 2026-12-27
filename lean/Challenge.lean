import Mathlib

/-! The target statement, independent of the library.
True represents +1. A single b specifies the value on the whole tie set. -/
namespace Challenge
open Real

abbrev Cube (n : ℕ) := Fin n → Bool

def sg (b : Bool) : ℝ := if b then 1 else -1

def lin {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, a i * sg (x i)

noncomputable def Ex {n : ℕ} (F : Cube n → ℝ) : ℝ := (∑ x, F x) / 2 ^ n

def halfspace : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2

end Challenge
