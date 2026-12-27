import Half.BoxIntegral

/-! Normalization keeps the low 32 bits of the quotient in each 320-bit lane. -/
namespace Halfspace.Two.Sel.Middle.Packed

def factor := ceilQ (grid <<< 80) (797884*AA)

theorem scaled_lt {x : Nat} (h : x < 2^70) :
    factor*x + (2^80-1) < 2^104 := by
  have hb : factor ≤ 2^33 := by decide
  have := Nat.mul_le_mul hb (Nat.le_of_lt h)
  omega

theorem knot_lt {a : Param} (ha : a.B ≤ 330000) (left : Bool) (l p y m i : Nat) :
    scalarKnot a left l p y m (i+14) < 2^24 := by
  have h := scaled_lt (raw_lt ha left l p y m i)
  rw [Nat.mul_comm] at h
  change (scalarRaw a left l p y m (i+14)*factor+(2^80-1))/2^80 < 2^24
  omega

theorem low_shift (x i : Nat) :
    lane 320 i (x >>> 80) &&& 4294967295 = (lane 320 i x / 2^80) % 2^32 := by
  rw [low_word]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < 32
  · rw [lane_bit (by omega : j < 320), Nat.testBit_shiftRight, Nat.testBit_div_two_pow,
      lane_bit (by omega : j+80 < 320), show 80+(320*i+j) = 320*i+(j+80) by omega]
  · simp [hj]

theorem lane_normalize {n x : Nat} (hx : ∀ j < n, lane 320 j x < 2^70) (i : Nat) :
    lane 320 i (normalize n x) =
      if i < n then (factor*lane 320 i x + (2^80-1)) / 2^80 else 0 := by
  have hb (c : Nat) (hc : c < 2^80) (j : Nat) :
      lane 320 j (ones 320 n * c) = if j < n then c else 0 := by
    rw [Nat.mul_comm]
    exact lane_repeat (lift_lt hc (by decide : 80 ≤ 320)) (by decide) n j
  have hd (j : Nat) (hj : j < n) :
      lane 320 j (ones 320 n * mask 80) = 2^80-1 := by
    rw [mask_eq, hb _ (by decide), ite_eq_left hj]
  change lane 320 i (((x*factor+ones 320 n*mask 80) >>> 80) &&& (ones 320 n*4294967295)) = _
  rw [lane_and, hb _ (by decide)]
  by_cases hi : i < n
  · rw [ite_eq_left hi, ite_eq_left hi, low_shift, Nat.mul_comm x, lane_mul_add, hd i hi]
    · apply Nat.mod_eq_of_lt
      have := scaled_lt (hx i hi)
      omega
    · intro j hj
      rw [hd j (by omega)]
      exact lift_lt (scaled_lt (hx j (by omega))) (by decide)
  · simp [hi]

theorem normalize_eq {a : Param} (ha : a.B ≤ 330000) (left : Bool) (l p y m : Nat) :
    normalize (knots a) (rawWord a left l p y m) =
      sumN (knots a) (fun i => scalarKnot a left l p y m (i+14) <<< (320*i)) := by
  apply lane_ext (by decide : 0 < 320)
  intro i
  have hr (j : Nat) (hj : j < knots a) :
      lane 320 j (rawWord a left l p y m) < 2^70 := by
    simp only [lane_raw ha left l p y m hj]
    exact raw_lt ha left l p y m j
  have hk (j : Nat) (_ : j < knots a) : scalarKnot a left l p y m (j+14) < 2^320 :=
    lift_lt (knot_lt ha left l p y m j) (by decide)
  rw [lane_normalize hr, lane_pack (fun j => scalarKnot a left l p y m (j+14)) hk]
  split
  · rename_i hi
    simp only [lane_raw ha left l p y m hi, scalarKnot, factor]
    rw [Nat.mul_comm (ceilQ _ _)]
  · rfl

end Halfspace.Two.Sel.Middle.Packed
