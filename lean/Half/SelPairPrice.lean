import Half.SelEndPrice
import Half.SelSliceUp

/-! # Reflected prices for the two parts of the cluster certificate -/

namespace Halfspace.Two.Sel
open Real
noncomputable section

def inversePair (u d : ℝ) := 1/4*((u/(u-d))^2+(u/(u+d))^2)

lemma inversePair_eq {u d : ℝ} (hd : 0 ≤ d) (hu : d < u) :
    inversePair u d = (1+(d/u)^2)/(2*(1-(d/u)^2)^2) := by
  have hp := hd.trans_lt hu
  have hl := sub_pos.mpr hu
  have hr : 0 < u+d := by positivity
  have hh : 0 < 1-(d/u)^2 := by
    nlinarith [div_nonneg hd hp.le, (div_lt_one hp).mpr hu]
  rw [eq_div_iff (by positivity), inversePair]
  field_simp
  ring

lemma inversePair_mono {u d U D : ℝ} (hu : U ≤ u) (hd : 0 ≤ d) (hD : d ≤ D) (he : D < U) :
    inversePair u d ≤ inversePair U D := by
  have h₀ := hd.trans hD
  have hp := h₀.trans_lt he
  have h₁ : d/u ≤ D/U := by gcongr
  have h₂ := pow_le_pow_left₀ (div_nonneg hd (hp.le.trans hu)) h₁ 2
  have h₃ : 0 < 1-(D/U)^2 := by nlinarith [div_nonneg h₀ hp.le, (div_lt_one hp).mpr he]
  rw [inversePair_eq hd (hD.trans_lt (he.trans_le hu)), inversePair_eq h₀ he]
  gcongr

lemma inverse_pair_le {u d U D T : ℝ} (ht : 0 < T) (hu : U ≤ u)
    (hd : 0 ≤ d) (hD : d ≤ D) (he : D < U) :
    u^2*(kernel weight T (u-d)+kernel weight T (u+d)) ≤ inversePair U D := by
  have hp := hD.trans_lt (he.trans_le hu)
  have hh (s : ℝ) (hs : 0 < s) : kernel weight T s ≤ (1/4)/s^2 := by
    simpa using kernel_le envelope ht (show (0:ℝ) < 1 by norm_num) hs
  refine le_trans ?_ (inversePair_mono hu hd hD he)
  refine (mul_le_mul_of_nonneg_left (add_le_add (hh _ (sub_pos.mpr hp))
    (hh _ (by linarith))) (sq_nonneg u)).trans_eq ?_
  rw [inversePair, div_pow, div_pow]
  ring

def multiplier (high : Bool) (u : ℝ) := if high then u^2 else 1

lemma multiplier_nonneg (high : Bool) (u : ℝ) : 0 ≤ multiplier high u := by
  unfold multiplier
  split <;> positivity

end

namespace Q

def endPrice (t : Q) := ((nat 4).div (nat 3) |>.add ((nat 6).mul (t.pow 2))).mul t

def endPricePair (T U D : Q) :=
  let a := (nat 1).sub ((U.sub D).div T)
  let b := (nat 1).sub ((U.add D).div T)
  ((endPrice a).add (endPrice b)).div (T.pow 2)

def inversePricePair (U D : Q) :=
  (((U.div (U.sub D)).pow 2).add ((U.div (U.add D)).pow 2)).div (nat 4)

def pricePair (high : Bool) (T U D : Q) :=
  if high then inversePricePair U D else endPricePair T U D

lemma val_endPrice (t : Q) : (endPrice t).val = (4/3+6*t.val^2)*t.val := by
  simp [endPrice,val_add,val_mul,val_div,val_nat,val_pow]

lemma val_endPair {T U D : Q} (hd : D.val ≤ U.val) :
    (endPricePair T U D).val = endPair T.val U.val D.val := by
  simp only [endPricePair,val_div,val_add,val_endPrice,val_sub,val_nat,val_pow,
    Nat.cast_one,max_eq_left (sub_nonneg.mpr hd),endPair,endPoly]

lemma val_inversePair {U D : Q} (hd : D.val ≤ U.val) :
    (inversePricePair U D).val = inversePair U.val D.val := by
  simp only [inversePricePair,val_div,val_add,val_sub,val_nat,val_pow,
    Nat.cast_ofNat,max_eq_left (sub_nonneg.mpr hd),inversePair]
  ring

lemma pricePair_ge {u d : ℝ} {T U D : Q} {high : Bool} (ht : 0 < T.val) (hu : U.val ≤ u)
    (hd : 0 ≤ d) (hD : d ≤ D.val) (he : D.val < U.val)
    (hl : high = false → 3/4 ≤ (U.val-D.val)/T.val) :
    multiplier high u * (kernel weight T.val (u-d)+kernel weight T.val (u+d)) ≤
      (pricePair high T U D).val := by
  cases high
  · simp only [multiplier, Bool.false_eq_true, ite_false, pricePair, one_mul, val_endPair he.le]
    exact end_pair_le ht hu hd hD (hl rfl)
  · simp only [multiplier, ite_true, pricePair, val_inversePair he.le]
    exact inverse_pair_le ht hu hd hD he

end Q
end Halfspace.Two.Sel
