import Half.BoxDigits

/-! Guarded lane comparisons and the shape of a decoded potential. -/
namespace Halfspace.Two.Sel.Middle.Packed

variable {i n a b off : Nat}

theorem mask_eq (n : Nat) : mask n = 2^n - 1 := by
  rw [mask, Nat.shiftLeft_eq, Nat.one_mul]

theorem low_word (x : Nat) : x &&& 4294967295 = x % 2^32 :=
  Nat.and_two_pow_sub_one_eq_mod x 32

theorem lane_clip (p n i : Nat) : lane 32 i (clipLeft p n) = lane 32 (max n i) p := by
  unfold clipLeft
  dsimp only
  rw [low_word]
  change lane 32 i (_ + lane 32 n p * ones 32 n) = _
  have he := lane_repeat (lane_lt 32 n p) (by decide) n
  rw [lane_add, lane_shl, he, lane_shr]
  · by_cases h : n ≤ i
    · simp [h, Nat.not_lt.mpr h, Nat.sub_add_cancel h]
    · simp [h, Nat.lt_of_not_ge h, max_eq_left (Nat.le_of_not_ge h)]
  · intro j _
    rw [lane_shl, he, lane_shr]
    split_ifs <;> first | omega | simpa using lane_lt 32 n p | simpa using lane_lt 32 (j-n+n) p

theorem spread_bound (n v i : Nat) : lane 32 i (spread (n+1) v) < 65536 := by
  induction n generalizing v with
  | succ n ih => rw [spread]; exact ih _
  | zero =>
    rw [spread, spread]
    change lane 32 i ((_ : Nat) &&& mask 16 * ones 32 512) < _
    rw [lane_and, lane_repeat (by decide : mask 16 < 2^32) (by decide), mask_eq]
    split
    · rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    · simp

theorem pot_lane (n v i : Nat) :
    lane 32 i (potWord n v) = 10 * lane 32 (i-n) (spread 9 v) := by
  rw [potWord, lane_clip, lane_shl, ite_eq_left (le_max_left _ _),
    show max n i - n = i-n by omega, lane_mul]
  intro j _
  have : lane 32 j (spread 9 v) < 65536 := spread_bound 8 v j
  omega

theorem slot_lane (r : Row) (k f i : Nat)
    (h : ∃ vs : List Nat, r.vals = vs.map (potWord (r.start-140))) :
    lane 32 i (slot r k f) ≤ 655350 ∧
    lane 32 i (slot r k f) = lane 32 (max (r.start-140) i) (slot r k f) := by
  obtain ⟨vs, hv⟩ := h
  rw [slot, hv, List.getElem?_map]
  cases vs[k*6+f]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some, pot_lane]
    rw [show max (r.start-140) i - (r.start-140) = i-(r.start-140) by omega]
    have : lane 32 (i-(r.start-140)) (spread 9 v) < 65536 := spread_bound 8 v _
    omega

theorem lane_guard (hi : i < n) : lane 32 i (guardWord n) = 2^31 := by
  have he (c : Nat) (hc : c < 2^32) : lane 32 i (ones 32 n * c) = c := by
    rw [Nat.mul_comm, lane_repeat hc (by decide), ite_eq_left hi]
  exact (congrArg (lane 32 i) (Nat.shiftLeft_eq (ones 32 n) 31)).trans (he _ (by decide))

theorem guard_bit (hi : i < n) (ho : off ≤ i) :
    ((guardWord n >>> (32*off)) <<< (32*off)).testBit (32*i+31) = true := by
  rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.testBit_shiftRight,
    show 32*off+(32*i+31-32*off) = 32*i+31 by omega,
    ← lane_bit (by decide : 31 < 32), lane_guard hi, Nat.testBit_two_pow_self]

theorem guard_le (hi : i < n)
    (ha : ∀ j ≤ i, lane 32 j a < 2^31) (hb : ∀ j ≤ i, lane 32 j b < 2^31)
    (h : (guardWord n + a - b).testBit (32*i+31) = true) :
    lane 32 i b ≤ lane 32 i a := by
  have he (j : Nat) (hj : j ≤ i) :
      lane 32 j (guardWord n + a) = 2^31 + lane 32 j a := by
    rw [lane_add, lane_guard (by omega)]
    intro t ht
    rw [lane_guard (by omega)]
    have := ha t (by omega)
    omega
  have ble : b ≤ guardWord n + a := by
    by_contra! h'
    rw [Nat.sub_eq_zero_of_le h'.le, Nat.zero_testBit] at h
    contradiction
  have hd := lane_diff (i := i) (Nat.sub_add_cancel ble) (by
    intro j hj
    rw [he j hj]
    have := hb j hj
    omega)
  rw [he i (by omega)] at hd
  rw [← lane_bit (by decide : 31 < 32)] at h
  have := Nat.ge_two_pow_of_testBit h
  omega

theorem dominates_le (hi : i < n) (ho : off ≤ i)
    (ha : ∀ j ≤ i, lane 32 j a < 2^31) (hb : ∀ j ≤ i, lane 32 j b < 2^31)
    (h : dominates n off a b = true) : lane 32 i b ≤ lane 32 i a := by
  apply guard_le hi ha hb
  have he := congrArg (fun z : Nat => z.testBit (32*i+31)) (eq_of_beq h)
  simpa only [Nat.testBit_and, guard_bit hi ho, Bool.and_true] using he

end Halfspace.Two.Sel.Middle.Packed
