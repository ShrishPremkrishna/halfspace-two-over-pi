import Half.BoxStencil

/-! Decode the complete price, including the final endpoint. -/
namespace Halfspace.Two.Sel.Middle.Packed

def Domain (a : Param) : Prop := a.B ≤ 330000 ∧ a.last % 10 = 0

theorem domain_params {d : BoxData} (h : validBox d = true) : Domain (params d) := by
  simp only [validBox, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Domain params
  dsimp only
  split <;> constructor <;> omega

def Cost (a : Param) (word : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, i+140 ≤ a.last → lane 32 i word = f (i+140) ∧ lane 32 i word ≤ 20*2^24

theorem lane_mask {k i n : Nat} (hi : i < n) (x : Nat) :
    lane k i (x &&& mask (k*n)) = lane k i x := by
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · have hb : k*i+j < k*n :=
      Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left k hi)
    rw [lane_bit hj, lane_bit hj, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
  · have hz (y : Nat) : (lane k i y).testBit j = false :=
      Nat.testBit_lt_two_pow (lift_lt (lane_lt _ _ _) (Nat.le_of_not_gt hj))
    rw [hz, hz]

theorem cost_interp {a : Param} (ha : Domain a) {f : Nat → Nat}
    (hf : ∀ j, f (j+14) < 2^24) :
    Cost a ((convolve (fun j => f (j+14)) (knots a) >>> 288) &&& mask (32*(a.last+1-140)))
      (fun t => (10-t%10)*f (t/10) + t%10*f (t/10+1)) := by
  intro i hi
  have hl := ha.2
  have hk : i/10 < knots a := by unfold knots; omega
  have he : i%10 ≠ 0 → i/10+1 < knots a := by unfold knots; omega
  rw [lane_mask (by omega : i < a.last+1-140), show 288 = 32*9 by decide, lane_shr]
  constructor
  · dsimp only
    rw [show i+9 = 10*(i/10)+i%10+9 by omega,
        lane_interp (f := fun j => f (j+14)) hf (by omega) hk he,
        show (i+140)%10 = i%10 by omega, show (i+140)/10 = i/10+14 by omega,
        show i/10+1+14 = i/10+14+1 by omega]
  · rw [lane_convolve (f := fun j => f (j+14)) hf]
    exact interp_le hf _ _

theorem cost_price {a : Param} (ha : Domain a) (left : Bool) (l p y m : Nat) :
    Cost a (price a (basis a left) (bellWord l) p y m) (scalarPrice a left l p y m) := by
  change Cost a (((normalize (knots a) (rawWord a left l p y m) * triangular) >>> 288) &&&
    mask (32*(a.last+1-140))) _
  simp only [normalize_eq ha.1]
  exact cost_interp (f := scalarKnot a left l p y m) ha (knot_lt ha.1 left l p y m)

end Halfspace.Two.Sel.Middle.Packed
