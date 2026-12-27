import Half.BoxScalar
import Mathlib.Tactic.Ring

/-! Arithmetic in fixed-width lanes. Carry bounds only concern the digits
up to the requested one. Higher lanes may contain arbitrary data. -/
namespace Halfspace.Two.Sel.Middle.Packed

def lane (k i x : Nat) := (x >>> (k*i)) % 2^k

variable {k i n x y c : Nat}

theorem lane_lt (k i x : Nat) : lane k i x < 2^k :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem lane_div (k i x : Nat) : lane k i x = x / (2^k)^i % 2^k := by
  rw [lane, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

@[simp] theorem lane_zero (k i : Nat) : lane k i 0 = 0 := by
  simp [lane_div]

theorem lane_mod (k i x : Nat) :
    x % (2^k)^(i+1) = x % (2^k)^i + (2^k)^i * lane k i x := by
  rw [lane_div, Nat.pow_succ, Nat.mod_mul]

theorem lane_ext (hk : 0 < k) (h : ∀ i, lane k i x = lane k i y) : x = y := by
  have aux (j : Nat) (hj : j < k) (i : Nat) : x.testBit (k*i+j) = y.testBit (k*i+j) := by
    have e := congrArg (fun z : Nat => z.testBit j) (h i)
    simpa [lane, hj] using e
  apply Nat.eq_of_testBit_eq
  intro j
  simpa [Nat.div_add_mod] using aux _ (Nat.mod_lt j hk) (j/k)

theorem lane_mul_add (h : ∀ j ≤ i, c * lane k j x + lane k j y < 2^k) :
    lane k i (c*x+y) = c * lane k i x + lane k i y := by
  have hm : ∀ t ≤ i+1, (c*x+y) % (2^k)^t = c*(x % (2^k)^t) + y % (2^k)^t := by
    intro t
    induction t with
    | zero => simp [Nat.mod_one]
    | succ t ih =>
      intro ht
      have ht' : t ≤ i := by omega
      have b := Nat.mod_lt (c*x+y) (Nat.pow_pos (Nat.two_pow_pos k) (n := t))
      rw [ih (by omega)] at b
      have e : c*(x % (2^k)^(t+1)) + y % (2^k)^(t+1) < (2^k)^(t+1) := by
        rw [lane_mod, lane_mod, show c*(x % (2^k)^t + (2^k)^t * lane k t x) +
              (y % (2^k)^t + (2^k)^t * lane k t y) =
            c*(x % (2^k)^t) + y % (2^k)^t + (2^k)^t*(c*lane k t x+lane k t y) by ring]
        have ht'' := Nat.mul_le_mul_left ((2^k)^t) (h t ht')
        rw [Nat.mul_succ, ← Nat.pow_succ] at ht''
        exact Nat.lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left b _) ht''
      rw [← Nat.mod_eq_of_lt e, Nat.add_mod (c*x) y, Nat.mul_mod c x,
        Nat.mod_add_mod, Nat.add_mod (c * (x % _)) (y % _), Nat.mul_mod c (x % _),
        Nat.mod_mod, Nat.mod_mod, Nat.mod_add_mod]
  have e := hm (i+1) (by omega)
  rw [lane_mod, lane_mod, lane_mod, hm i (by omega)] at e
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.two_pow_pos k) (n := i))
  apply Nat.add_left_cancel (n := c*(x % (2^k)^i) + y % (2^k)^i)
  rw [e]
  ring

theorem lane_add (h : ∀ j ≤ i, lane k j x + lane k j y < 2^k) :
    lane k i (x+y) = lane k i x + lane k i y := by
  simpa using lane_mul_add (c := 1) (x := x) (y := y) (k := k) (i := i) (by simpa)

theorem lane_mul (h : ∀ j ≤ i, c * lane k j x < 2^k) :
    lane k i (c*x) = c * lane k i x := by
  simpa using lane_mul_add (c := c) (x := x) (y := 0) (k := k) (i := i) (by simpa)

theorem lane_shr (k n i x : Nat) : lane k i (x >>> (k*n)) = lane k (i+n) x := by
  rw [lane, lane, ← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm (k*i)]

theorem lane_shl (k n i x : Nat) :
    lane k i (x <<< (k*n)) = if n ≤ i then lane k (i-n) x else 0 := by
  split
  · rename_i h
    simpa [Nat.sub_add_cancel h] using lane_shr k n (i-n) (x <<< (k*n)) |>.symm
  · rename_i h
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
    rw [hu, lane_div, Nat.shiftLeft_eq, Nat.pow_mul, Nat.pow_add, Nat.pow_succ,
      show x*((2^k)^i*2^k*(2^k)^u) = (2^k)^i*(x*(2^k)^u*2^k) by ring,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (Nat.two_pow_pos _)), Nat.mul_mod_left]

theorem lane_small (hx : x < 2^k) (i : Nat) :
    lane k i x = if i = 0 then x else 0 := by
  cases i with
  | zero => simp [lane, Nat.mod_eq_of_lt hx]
  | succ i =>
    have h := Nat.pow_le_pow_right (Nat.two_pow_pos k) (show 1 ≤ i+1 by omega)
    rw [Nat.pow_one] at h
    simp [lane_div, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx h)]

theorem lane_single (hx : x < 2^k) (i n : Nat) :
    lane k i (x <<< (k*n)) = if i = n then x else 0 := by
  rw [lane_shl, lane_small hx]
  split_ifs <;> omega

theorem lane_pack (f : Nat → Nat) (hf : ∀ j < n, f j < 2^k) (i : Nat) :
    lane k i (sumN n fun j => f j <<< (k*j)) = if i < n then f i else 0 := by
  induction n generalizing i with
  | zero => simp [sumN]
  | succ n ih =>
    have h := hf n (by omega)
    have e := ih (fun j hj => hf j (by omega))
    rw [sumN, lane_add, lane_single h, e]
    · split_ifs <;> first | omega | subst i; omega
    · intro j _
      rw [lane_single h, e]
      by_cases hj : j < n
      · have := hf j (by omega)
        split_ifs <;> omega
      · split_ifs <;> omega

theorem ones_eq (hk : 0 < k) (n : Nat) :
    ones k n = sumN n (fun j => 1 <<< (k*j)) := by
  have h : 1 < 2^k := Nat.one_lt_two_pow (by omega)
  have he (m : Nat) :
      sumN m (fun j => 1 <<< (k*j)) * (2^k-1) + 1 = (2^k)^m := by
    induction m with
    | zero => simp [sumN]
    | succ m ih =>
      rw [sumN, Nat.add_mul, Nat.add_assoc, ih, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.pow_mul, Nat.pow_succ]
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [ones, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_mul,
    ← he, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem lane_ones (hk : 0 < k) (n i : Nat) :
    lane k i (ones k n) = if i < n then 1 else 0 := by
  rw [ones_eq hk]
  exact lane_pack (fun _ => 1) (fun _ _ => Nat.one_lt_two_pow (by omega)) i

theorem lane_repeat (hc : c < 2^k) (hk : 0 < k) (n i : Nat) :
    lane k i (c * ones k n) = if i < n then c else 0 := by
  rw [lane_mul, lane_ones hk]
  · split <;> simp
  · intro j _
    rw [lane_ones hk]
    split <;> simp [hc]

theorem lane_and (k i x y : Nat) :
    lane k i (x &&& y) = lane k i x &&& lane k i y := by
  rw [lane, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  rfl

theorem lane_bit {j : Nat} (hj : j < k) (i x : Nat) :
    (lane k i x).testBit j = x.testBit (k*i+j) := by simp [lane, hj]


/-- A digitwise comparison prevents carries in the reverse addition. -/
theorem lane_diff {z : Nat} (h : z + y = x)
    (hle : ∀ j ≤ i, lane 32 j y ≤ lane 32 j x) :
    lane 32 i z + lane 32 i y = lane 32 i x := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hd : (z+y) / (2^32)^i = z / (2^32)^i + y / (2^32)^i := by
      have hm : (z+y) % (2^32)^i = z % (2^32)^i + y % (2^32)^i := by
        have haux (t : Nat) (ht : t ≤ i) :
            (z+y) % (2^32)^t = z % (2^32)^t + y % (2^32)^t := by
          induction t with
          | zero => simp [Nat.mod_one]
          | succ t iht =>
            have he := ih t ht (fun j hj => hle j (by omega))
            rw [lane_mod, lane_mod, lane_mod, iht (by omega), h, ← he]
            ring
        exact haux i (by omega)
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.two_pow_pos 32) (n := i))
      rw [Nat.mul_add]
      have a := Nat.mod_add_div (z+y) ((2^32)^i)
      rw [hm] at a
      have b := Nat.mod_add_div z ((2^32)^i)
      have d := Nat.mod_add_div y ((2^32)^i)
      omega
    have he := hle i (by omega)
    rw [← h, lane_div 32 i (z+y), hd, Nat.add_mod, ← lane_div, ← lane_div] at he ⊢
    have hz := lane_lt 32 i z
    have hy := lane_lt 32 i y
    omega

end Halfspace.Two.Sel.Middle.Packed
