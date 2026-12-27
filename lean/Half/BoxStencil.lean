import Half.BoxNormalize

/-! Only two adjacent knots can contribute to a digit of the convolution. -/
namespace Halfspace.Two.Sel.Middle.Packed

theorem stencil_lane (i n : Nat) :
    lane 32 i (triangular <<< (32*(10*n))) =
      if i/10 = n then i%10+1 else if i/10 = n+1 then 9-i%10 else 0 := by
  have ht (j : Nat) : lane 32 j triangular =
      if j < 19 then 10-absDiff 9 j else 0 :=
    lane_pack (fun k => 10-absDiff 9 k) (fun _ _ => by omega) j
  rw [lane_shl, ht]
  unfold absDiff
  split_ifs <;> omega

def interp (f : Nat → Nat) (n i : Nat) :=
  (if i/10 < n then f (i/10)*(i%10+1) else 0) +
  (if 0 < i/10 ∧ i/10 ≤ n then f (i/10-1)*(9-i%10) else 0)

theorem interp_le {f : Nat → Nat} (hf : ∀ j, f j < 2^24) (n i : Nat) :
    interp f n i ≤ 20*2^24 := by
  have h₁ := Nat.mul_le_mul (Nat.le_of_lt (hf (i/10))) (show i%10+1 ≤ 10 by omega)
  have h₂ := Nat.mul_le_mul (Nat.le_of_lt (hf (i/10-1))) (show 9-i%10 ≤ 10 by omega)
  unfold interp
  split_ifs <;> omega

theorem interp_step (f : Nat → Nat) (n i : Nat) :
    f n * lane 32 i (triangular <<< (32*(10*n))) + interp f n i = interp f (n+1) i := by
  rw [stencil_lane]
  unfold interp
  by_cases he : i/10 = n
  · rw [he]
    split_ifs <;> omega
  by_cases hd : i/10 = n+1
  · rw [hd, Nat.add_sub_cancel]
    split_ifs <;> omega
  rw [ite_eq_right he, ite_eq_right hd, Nat.mul_zero, Nat.zero_add]
  split_ifs <;> omega

def convolve (f : Nat → Nat) (n : Nat) :=
  (sumN n fun j => f j <<< (320*j)) * triangular

theorem convolve_succ (f : Nat → Nat) (n : Nat) :
    convolve f (n+1) = f n * (triangular <<< (32*(10*n))) + convolve f n := by
  rw [convolve, sumN, Nat.add_mul, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      ← Nat.mul_assoc 32 10 n, convolve]
  rw [Nat.mul_right_comm (f n), Nat.mul_assoc (f n)]

theorem lane_convolve {f : Nat → Nat} (hf : ∀ j, f j < 2^24) (n i : Nat) :
    lane 32 i (convolve f n) = interp f n i := by
  induction n generalizing i with
  | zero =>
    simp only [convolve, sumN, Nat.zero_mul, lane_zero, interp]
    split_ifs <;> omega
  | succ n ih =>
    rw [convolve_succ, lane_mul_add, ih, interp_step]
    intro j _
    rw [ih, interp_step]
    exact Nat.lt_of_le_of_lt (interp_le hf _ _) (by decide)

theorem lane_interp {f : Nat → Nat} (hf : ∀ j, f j < 2^24) {n k j : Nat}
    (hj : j < 10) (hk : k < n) (he : j ≠ 0 → k+1 < n) :
    lane 32 (10*k+j+9) (convolve f n) = (10-j)*f k + j*f (k+1) := by
  rw [lane_convolve hf, interp]
  by_cases hz : j = 0
  · subst j
    rw [show (10*k+0+9)/10 = k by omega, show (10*k+0+9)%10 = 9 by omega,
      ite_eq_left hk]
    simp [Nat.mul_comm]
  · rw [show (10*k+j+9)/10 = k+1 by omega, show (10*k+j+9)%10 = j-1 by omega,
        ite_eq_left (he hz), ite_eq_left (by omega), Nat.add_sub_cancel,
        Nat.sub_add_cancel (by omega : 1 ≤ j), show 9-(j-1) = 10-j by omega]
    ring

end Halfspace.Two.Sel.Middle.Packed
