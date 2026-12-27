import Half.BoxBounds

/-! Extracting the three kinds of lookup table. -/
namespace Halfspace.Two.Sel.Middle.Packed

set_option maxHeartbeats 50000

theorem pack_lt {k : Nat} (f : Nat → Nat) {n : Nat} (hf : ∀ j < n, f j < 2^k) :
    (sumN n fun j => f j <<< (k*j)) < (2^k)^n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN, Nat.shiftLeft_eq, Nat.pow_mul]
    have he := Nat.mul_le_mul_right ((2^k)^n) (hf n (by omega))
    rw [Nat.succ_mul, ← Nat.pow_succ'] at he
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ih (fun j hj => hf j (by omega))) _) he

theorem pack_bits {k : Nat} (f : Nat → Nat) {n : Nat} (hf : ∀ j < n, f j < 2^k) :
    (sumN n fun j => f j <<< (k*j)) < 2^(k*n) := by
  rw [Nat.pow_mul]
  exact pack_lt f hf

theorem lane_nested {k n i : Nat} (hi : i < n) (b x : Nat) :
    lane k i (lane (k*n) b x) = lane k (n*b+i) x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · have h : k*i+j < k*n :=
      Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left k hi)
    rw [lane_bit hj, lane_bit h, lane_bit hj, Nat.mul_add k, Nat.mul_assoc k, Nat.add_assoc]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (lane_lt _ _ _)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (lane_lt _ _ _)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)))]

private theorem lane_blocks (g : Nat → Nat) (hg : ∀ i, g i < 2^32)
    {i : Nat} (hi : i < 5000) :
    lane 32 i (sumN 50 fun b =>
      (sumN 100 fun j => g (100*b+j) <<< (32*j)) <<< (3200*b)) = g i := by
  let table := sumN 50 fun b =>
      (sumN 100 fun j => g (100*b+j) <<< (32*j)) <<< (3200*b)
  let f := fun b j => g (100*b+j)
  let chunk := fun b => sumN 100 (fun j => f b j <<< (32*j))
  have hf (b j : Nat) (_ : j < 100) : f b j < 2^32 :=
    hg _
  have hc (b : Nat) (_ : b < 50) : chunk b < 2^(32*100) := by
    exact pack_bits (f b) (hf b)
  have he := lane_nested (k := 32) (Nat.mod_lt i (by decide : 0 < 100)) (i/100) table
  rw [Nat.div_add_mod] at he
  change lane 32 i table = g i
  rw [← he]
  have h : lane (32*100) (i/100) table = chunk (i/100) :=
    (lane_pack _ hc (i/100)).trans (ite_eq_left (by omega))
  rw [h]
  exact (lane_pack _ (hf (i/100)) (i%100)).trans (by
    rw [ite_eq_left (by omega)]; unfold f; rw [Nat.div_add_mod])

theorem lane_gSquares {i : Nat} (hi : i < 5000) : lane 32 i gSquares = gPower i 2 :=
  lane_blocks (fun j => gPower j 2) (fun _ => Nat.lt_of_le_of_lt (gPower_le _ _) (by decide)) hi

private theorem lookup_at (tab i m : Nat) (h : lane 32 i tab = gPower i 2) :
    gLookup tab i m = gPower i m := by
  unfold gLookup
  rw [low_word]
  change (if m == 2 then lane 32 i tab else if m == 4 then mulUp (lane 32 i tab)
    (lane 32 i tab) else mulUp (mulUp (lane 32 i tab) (lane 32 i tab)) (lane 32 i tab)) = _
  simp only [h, gPower, Nat.reduceBEq, ite_true]

theorem lookup_eq {i : Nat} (hi : i < 5000) (m : Nat) :
    gLookup gSquares i m = gPower i m :=
  lookup_at _ _ _ (lane_gSquares hi)

theorem lane_bell (l : Nat) {i : Nat} (hi : i < 212) :
    lane 32 i (bellWord l) = gauss (l*l+(i*grid)^2) :=
  (lane_pack (fun j => gauss (l*l+(j*grid)^2)) (n := 212) (k := 32)
    (fun _ _ => Nat.lt_of_le_of_lt (gauss_le _) (by decide)) i).trans (ite_eq_left hi)

theorem wide_lt {x k : Nat} (h : x ≤ 3000000000) (hk : 32 ≤ k) : x < 2^k :=
  Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le (by decide : 3000000000 < 2^32)
    (Nat.pow_le_pow_right (by decide) hk))

theorem lane_kernel {a : Param} (ha : a.B ≤ 330000) (left : Bool) {j : Nat}
    (hj : j < 212) (i : Nat) :
    lane 320 i (kernelWord a left j) =
      if i < knots a then rectWeight a left (i+14) j else 0 :=
  lane_pack (fun t => rectWeight a left (t+14) j)
    (fun _ _ => wide_lt (rectWeight_le ha left (by omega) hj) (by decide)) i

end Halfspace.Two.Sel.Middle.Packed
