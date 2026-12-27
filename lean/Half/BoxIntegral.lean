import Half.BoxTables

/-! The packed integral stops at exactly the scalar stopping index. -/
namespace Halfspace.Two.Sel.Middle.Packed

theorem stop_le (f : Nat → Nat) (n j : Nat) : stopOffset f n j ≤ j+n := by
  induction n generalizing j with
  | zero => simp [stopOffset]
  | succ n ih =>
    rw [stopOffset]
    have := ih (j+1)
    split <;> omega

private theorem loop_sum (tab fl p y m : Nat) (w g f : Nat → Nat)
    (hs : ∀ j, g j >>> 32 = g (j+1))
    (hf : ∀ j < 212,
      let idx := (p+y*(j*grid)/(m*A)-A)/100
      f j = if idx ≥ 5000 then 0 else mulUp (g j &&& 4294967295) (gLookup tab idx m) - fl)
    (n j : Nat) (hn : j+n ≤ 212) :
    integralLoop tab fl p y m ((List.range' j n).map w) (g j) j +
        sumN j (fun t => f t * w t) =
      sumN (stopOffset f n j) (fun t => f t * w t) := by
  induction n generalizing j with
  | zero => simp [List.range', integralLoop, stopOffset]
  | succ n ih =>
    rw [List.range', List.map_cons, integralLoop, stopOffset]
    have he := hf j (by omega)
    dsimp only at he ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at he
      simp only [he, beq_self_eq_true, ite_true, Nat.zero_add]
    · rename_i h
      rw [ite_eq_right h] at he
      split
      · rename_i hp
        rw [Nat.sub_eq_zero_of_le hp] at he
        simp only [he, beq_self_eq_true, ite_true, Nat.zero_add]
      · rename_i hp
        have hne : (f j == 0) = false := by simp [he, Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_not_ge hp))]
        rw [hne, hs, ← he]
        have hi := ih (j+1) (by omega)
        rw [sumN] at hi
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_comm (f j * w j), Nat.add_assoc, hi]

def rawWord (a : Param) (left : Bool) (l p y m : Nat) :=
  integralLoop gSquares floorLower p y m ((List.range 212).map (kernelWord a left)) (bellWord l) 0

private theorem rect_eq (l p y m j : Nat) (hj : j < 212) :
      let idx := (p+y*(j*grid)/(m*A)-A)/100
      rect l p y m j = if idx ≥ 5000 then 0 else
        mulUp ((bellWord l >>> (32*j)) &&& 4294967295) (gLookup gSquares idx m) - floorLower := by
    have hb : (bellWord l >>> (32*j)) &&& 4294967295 = gauss (l*l+(j*grid)^2) :=
      (low_word _).trans (lane_bell l hj)
    unfold rect
    dsimp only
    split
    · rename_i h
      rw [gPower_zero h, show ∀ x, mulUp x 0 = 0 by
        intro x; rw [mulUp, Nat.mul_zero]; decide, Nat.zero_sub]
    · rename_i h
      simp only [hb, lookup_eq (Nat.lt_of_not_ge h)]

private theorem loop_zero (tab fl p y m gs N : Nat) (hn : N ≤ 212) (w f : Nat → Nat)
    (hf : ∀ j < 212,
      let idx := (p+y*(j*grid)/(m*A)-A)/100
      f j = if idx ≥ 5000 then 0 else
        mulUp ((gs >>> (32*j)) &&& 4294967295) (gLookup tab idx m) - fl) :
    integralLoop tab fl p y m ((List.range N).map w) gs 0 =
      sumN (stopOffset f N 0) (fun j => f j * w j) := by
  have hs (j : Nat) : (gs >>> (32*j)) >>> 32 = gs >>> (32*(j+1)) := by
    rw [← Nat.shiftRight_add, Nat.mul_add, Nat.mul_one]
  have h := loop_sum tab fl p y m w (fun j => gs >>> (32*j)) f hs hf N 0 (by omega)
  have hz : sumN 0 (fun j => f j * w j) = 0 := rfl
  simp only [hz, Nat.add_zero, Nat.mul_zero, Nat.shiftRight_zero] at h
  simp only [List.range_eq_range']
  exact h

theorem rawWord_eq (a : Param) (left : Bool) (l p y m : Nat) :
    rawWord a left l p y m = sumN (stopOffset (rect l p y m) 212 0)
      (fun j => rect l p y m j * kernelWord a left j) := by
  exact loop_zero gSquares floorLower p y m (bellWord l) 212 (by decide) (kernelWord a left)
    (rect l p y m) (rect_eq l p y m)

def partialRaw (a : Param) (left : Bool) (l p y m i n : Nat) :=
  sumN n (fun j => rect l p y m j * rectWeight a left (i+14) j)

theorem partial_le {a : Param} (ha : a.B ≤ 330000) (left : Bool) (l p y m i : Nat)
    {n : Nat} (hn : n ≤ 212) : partialRaw a left l p y m i n ≤ 3000000000000000000*n := by
  induction n with
  | zero => simp [partialRaw, sumN]
  | succ n ih =>
    have he : rect l p y m n * rectWeight a left (i+14) n ≤ 3000000000000000000 :=
      Nat.mul_le_mul (rect_le _ _ _ _ _) (rectWeight_le ha left (by omega) hn)
    rw [Nat.mul_succ, Nat.add_comm (3000000000000000000*n)]
    exact Nat.add_le_add he (ih (by omega))

theorem partial_lt {a : Param} (ha : a.B ≤ 330000) (left : Bool) (l p y m i : Nat)
    {n : Nat} (hn : n ≤ 212) : partialRaw a left l p y m i n < 2^70 := by
  have := partial_le ha left l p y m i hn
  omega

theorem lift_lt {x k r : Nat} (h : x < 2^k) (hk : k ≤ r) : x < 2^r :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk)

theorem lane_partial {a : Param} (ha : a.B ≤ 330000) (left : Bool) (l p y m : Nat)
    {n : Nat} (hn : n ≤ 212) {i : Nat} (hi : i < knots a) :
    lane 320 i (sumN n (fun j => rect l p y m j * kernelWord a left j)) =
      partialRaw a left l p y m i n := by
  induction n generalizing i with
  | zero => simp [partialRaw, sumN]
  | succ n ih =>
    have he (j : Nat) (hj : j ≤ i) :
        rect l p y m n * lane 320 j (kernelWord a left n) +
          lane 320 j (sumN n (fun t => rect l p y m t * kernelWord a left t)) =
        partialRaw a left l p y m j (n+1) := by
      rw [ih (by omega) (by omega), lane_kernel ha left hn, ite_eq_left (by omega)]
      unfold partialRaw; rw [sumN.eq_2]
    rw [sumN, lane_mul_add, he i (by omega)]
    intro j hj
    rw [he j hj]
    exact lift_lt (partial_lt ha left l p y m j hn) (by decide)

theorem lane_raw {a : Param} (ha : a.B ≤ 330000) (left : Bool) (l p y m : Nat)
    {i : Nat} (hi : i < knots a) :
    lane 320 i (rawWord a left l p y m) = scalarRaw a left l p y m (i+14) := by
  simp only [rawWord_eq]
  exact lane_partial ha left l p y m (stop_le _ 212 0) hi

theorem raw_lt {a : Param} (ha : a.B ≤ 330000) (left : Bool) (l p y m i : Nat) :
    scalarRaw a left l p y m (i+14) < 2^70 :=
  partial_lt ha left l p y m i (stop_le _ 212 0)

end Halfspace.Two.Sel.Middle.Packed
