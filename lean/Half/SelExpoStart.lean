import Half.SelRound

/-! # Outward-rounded exp(-v/E)

Both signs of the enclosure use twelve squarings. The starting upper
polynomial is of degree four and the lower one of degree five. -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma epos : 0 < (E:ℝ) := by norm_num [E]

lemma exp_fifth {x : ℝ} (hx : 0 ≤ x) :
    1-x+x^2/2-x^3/6+x^4/24-x^5/120 ≤ exp (-x) := by
  let p := fun t : ℝ => 1-t+t^2/2-t^3/6+t^4/24-t^5/120
  have hp (t : ℝ) : HasDerivAt p (-1+t-t^2/2+t^3/6-t^4/24) t := by
    refine ((((((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv ?_
    norm_num
    ring
  have h := le_of_deriv_nonneg (f := fun t => 1-exp t*p t)
    (f' := fun t => exp t*t^5/120) (b := x) (fun t => by
      refine (((hasDerivAt_exp t).mul (hp t)).const_sub 1).congr_deriv ?_
      unfold p
      ring) (by simp [p]) (fun _ _ _ => by positivity) x hx le_rfl
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos x),mul_comm]
  exact sub_nonneg.mp h

lemma square_upper (n a : ℕ) :
    ((a:ℝ)/E)^(2^n) ≤ (sqExp true n a:ℝ)/E := by
  have he := epos
  induction n generalizing a with
  | zero => simp [sqExp]
  | succ n ih =>
    rw [sqExp,pow_succ' 2 n,pow_mul,ite_eq_left rfl,
      show a*a+(E-1) = a*a+E-1 by rw [Nat.add_sub_assoc (by decide : 1 ≤ E)]]
    refine le_trans ?_ (ih (ceilQ (a*a) E))
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_up (a*a) E) he.le)
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)

lemma square_lower (n a : ℕ) :
    (sqExp false n a:ℝ)/E ≤ ((a:ℝ)/E)^(2^n) := by
  have he := epos
  induction n generalizing a with
  | zero => simp [sqExp]
  | succ n ih =>
    simp only [sqExp,Bool.false_eq_true,ite_false,add_zero,pow_succ' 2 n,pow_mul]
    refine (ih _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    refine (div_le_div_of_nonneg_right (down_le (a*a) E) he.le).trans_eq ?_
    rw [Nat.cast_mul]
    ring

def polyNat (x : ℕ) :=
  (E-x)*(120*E^4)+60*x^2*E^3-20*x^3*E^2+5*x^4*E

lemma polyNat_cast {x : ℕ} (hx : x ≤ E) :
    (polyNat x:ℝ) = (E-(x:ℝ))*(120*E^4)+60*(x:ℝ)^2*E^3-20*(x:ℝ)^3*E^2+5*(x:ℝ)^4*E := by
  have hh : 20*x^3*E^2 ≤ 60*x^2*E^3 := by
    calc
      _ = 20*x^2*E^2*x := by ring
      _ ≤ 60*x^2*E^2*E := by gcongr; norm_num
      _ = _ := by ring
  unfold polyNat
  rw [Nat.cast_add,Nat.cast_sub (hh.trans (Nat.le_add_left _ _)),Nat.cast_add,
    Nat.cast_mul,Nat.cast_sub hx]
  push_cast
  rfl

lemma start_upper {x : ℕ} (hx : x ≤ E) :
    exp (-((x:ℝ)/E)) ≤ (ceilQ (polyNat x) (120*E^4):ℝ)/E := by
  have he := epos
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) he.le)
  rw [polyNat_cast hx]
  push_cast
  have h := exp_fourth (show 0 ≤ (x:ℝ)/E by positivity)
  convert (show exp (-((x:ℝ)/E)) ≤ 1-((x:ℝ)/E)+((x:ℝ)/E)^2/2-
    ((x:ℝ)/E)^3/6+((x:ℝ)/E)^4/24 by linarith only [h]) using 1
  field_simp
  ring

lemma start_lower {x : ℕ} (hx : x ≤ E) :
    (((polyNat x-x^5)/(120*E^4):ℕ):ℝ)/E ≤ exp (-((x:ℝ)/E)) := by
  have he := epos
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans ?_
  rw [cast_cut,polyNat_cast hx]
  push_cast
  rw [div_le_iff₀ he,div_le_iff₀ (by positivity)]
  apply max_le _ (by positivity)
  rw [← div_le_iff₀ (by positivity), ← div_le_iff₀ he]
  refine le_trans (le_of_eq ?_) (exp_fifth (show 0 ≤ (x:ℝ)/E by positivity))
  field_simp
  ring

end
end Halfspace.Two.Sel.Middle
