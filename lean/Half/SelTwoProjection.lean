import Half.SelListed
import Half.SelCredit

/-! # Project the indicator of the twos off the integer vector

A tangent to the fourth power with two different slopes then bounds
the fourth moment without optimizing any transcendental expression. -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {H β : ℝ}

def twos (k : Fin n → ℤ) (i : Fin n) : ℝ := if (k i).natAbs = 2 then 1 else 0

lemma self_twos (k : Fin n → ℤ) : dot (twos k) (twos k) = multiplicity k 2 := by
  rw [dot_self_eq,count_sum]
  apply sum_congr rfl
  intro i _
  unfold twos
  split <;> norm_num

lemma vec_abs_eq (hk : 0 ≤ k) (i : Fin n) : vec k i = ((k i).natAbs:ℝ) := by
  rw [← vec_natAbs,abs_of_nonneg]
  unfold vec; exact_mod_cast (show 0 ≤ k i from hk i)

lemma dot_twos (hk : 0 ≤ k) : dot (vec k) (twos k) = 2*multiplicity k 2 := by
  rw [dot,count_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [vec_abs_eq hk]
  unfold twos
  split
  next h => rw [h]; norm_num
  norm_num

lemma twos_upper (ha : Path.Normalized a H β) (k : Fin n → ℤ) :
    dot a (twos k) ≤ H*multiplicity k 2 := by
  rw [dot,count_sum,mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha.top i) ?_
  unfold twos
  split <;> norm_num

lemma two_mass (hu : ∀ i, (k i).natAbs ≤ 2) :
    mass k = (multiplicity k 1:ℝ) + 4*multiplicity k 2 := by
  rw [mass_counts (fun i => (hu i).trans (by decide : 2 ≤ 3)),
    mult_zero (j := 3) (fun i => by have := hu i; omega)]
  simp

lemma off_vector (ha : dot a a = 1) (hp : 0 < mass k) (v : Fin n → ℝ) :
    (mass k * dot a v - score a k * dot (vec k) v)^2 ≤
      radius a k^2 * (mass k * dot v v - dot (vec k) v ^ 2) := by
  let d := mass k
  let l := score a k
  let t := dot (vec k) v
  have hh := dot_cs (d • a - l • vec k) (d • v - t • vec k)
  rw [dot_sub_self,dot_sub_self,dot_sub_left,dot_sub_right,dot_sub_right] at hh
  simp only [dot_smul_left,dot_smul_right,dot_comm v (vec k),ha,
    show dot (vec k) (vec k) = mass k from rfl,show dot a (vec k) = score a k from rfl] at hh
  rw [radius_sq ha]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  unfold d l t at hh
  linarith only [hh]

lemma twos_lower (ha : Path.Normalized a H β) (hk : 0 ≤ k) (hu : ∀ i, (k i).natAbs ≤ 2)
    (hp : 0 < mass k) {s w : ℝ} (hw : 0 ≤ w) (hr : radius a k ≤ 0.70)
    (hs : s ≤ score a k) (h : (multiplicity k 1:ℝ)*multiplicity k 2 ≤ w^2) :
    2*multiplicity k 2*s - w*0.70 ≤ mass k * dot a (twos k) := by
  have hh := off_vector ha.unit hp (twos k)
  rw [self_twos,dot_twos hk,show mass k * (multiplicity k 2:ℝ)-(2*multiplicity k 2)^2 =
      (multiplicity k 1:ℝ)*multiplicity k 2 by rw [two_mass hu]; ring] at hh
  have hx := mul_le_mul (pow_le_pow_left₀ (radius_nonneg a k) hr 2) h (by positivity)
    (by norm_num : (0:ℝ) ≤ 0.70^2)
  rw [← mul_pow] at hx
  have hl := (abs_le.mp (abs_le_of_sq_le_sq (hh.trans hx) (by positivity))).1
  linarith only [hl,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(multiplicity k 2:ℝ))]

lemma fourth_line (x s : ℝ) : 4*s^3*x-3*s^4 ≤ x^4 := by
  linarith only [mul_nonneg (sq_nonneg (x-s)) (add_nonneg (sq_nonneg (x+s))
    (show 0 ≤ 2*s^2 by positivity))]

lemma twos_line (ha : Path.Normalized a H β) (hk : 0 ≤ k) (hu : ∀ i, (k i).natAbs ≤ 2)
    (p q : ℝ) :
    4*(p^3*score a k+(q^3-2*p^3)*dot a (twos k)) -
      3*(multiplicity k 1*p^4+multiplicity k 2*q^4) ≤ β^2 := by
  rw [← ha.moment,beta,score,dot,dot,count_sum,count_sum]
  simp only [mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [vec_abs_eq hk]
  unfold twos
  have hi := hu i
  interval_cases (k i).natAbs <;> norm_num <;>
    linarith only [fourth_line (a i) p,fourth_line (a i) q,show 0 ≤ a i^4 by positivity]

end
end Halfspace.Two.Sel.Middle
