import Half.SelActive

/-! # Arithmetic and analytic bounds for the fourth power of an unlisted vector -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {H β : ℝ} {k : Fin n → ℤ}

lemma fourth_congr (m : ℕ) : m^4 ≡ m^2 [MOD 12] := by
  have h : m ≡ m%12 [MOD 12] := (Nat.mod_modEq _ _).symm
  refine (h.pow 4).trans (Nat.ModEq.trans ?_ (h.pow 2).symm)
  have hh := Nat.mod_lt m (by decide : 0 < 12)
  interval_cases m%12 <;> decide

lemma fourth_integral {d : ℕ} (hd : mass k = d) (hp : 0 < mass k) (hr : 8 < ratio k) :
    ((d+12*(7*d/12+1):ℕ):ℝ) ≤ ∑ i, vec k i^4 := by
  let z := ∑ i, (k i).natAbs^4
  have hm : ∑ i, (k i).natAbs^2 = d := by
    rw [mass,dot_self_eq] at hd
    simp_rw [show ∀ i, vec k i^2 = ((k i).natAbs:ℝ)^2 from fun i => by rw [← vec_natAbs,sq_abs]] at hd
    exact_mod_cast hd
  have hz : (z:ℝ) = ∑ i, vec k i^4 := by
    unfold z
    push_cast
    exact sum_congr rfl fun i _ => by rw [← vec_natAbs,Even.pow_abs (by decide : Even 4)]
  have h : z ≡ d [MOD 12] := hm ▸
    (show z ≡ ∑ i, (k i).natAbs^2 [MOD 12] from Nat.ModEq.sum fun i _ => fourth_congr _)
  rw [ratio,lt_div_iff₀ hp,hd,← hz] at hr
  have h₁ : 8*d < z := by exact_mod_cast hr
  rw [← hz]
  apply Nat.cast_le.mpr
  unfold Nat.ModEq at h
  omega

lemma cube_linear (ha : Path.Normalized a H β) (k : Fin n → ℤ) :
    -(∑ i, a i^3*residual a k i) ≤ β*√(H^2-β^2)*radius a k := by
  let v := fun i => a i^3
  have hp := ha.positive
  have he : dot a (residual a k) = 0 := by
    rw [residual,dot_sub_right,dot_smul_right,ha.unit,mul_one,score,sub_self]
  have h₁ : dot v a = β^2 := by
    rw [← ha.moment,beta,dot]
    exact sum_congr rfl fun i _ => by simp only [v]; ring
  have h₂ : dot v v ≤ H^2*β^2 := by
    rw [← ha.moment,beta,dot_self_eq,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [show (v i)^2 = (a i)^2*(a i)^4 by unfold v; ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.nonneg i) (ha.top i) 2)
      (by positivity)
  have hv : dot (v - β^2 • a) (v - β^2 • a) ≤ β^2*(H^2-β^2) := by
    rw [dot_sub_self,dot_smul_right,dot_smul_left,dot_smul_right,ha.unit,h₁]
    linarith only [h₂]
  have hs := dot_cs (v - β^2 • a) (residual a k)
  rw [dot_sub_left,dot_smul_left,he,mul_zero,sub_zero,residual_sq ha.unit] at hs
  have hr := radius_nonneg a k
  apply le_of_sq_le_sq _ (by positivity)
  rw [neg_sq,mul_pow,mul_pow,sq_sqrt (sub_nonneg.mpr
    (pow_le_pow_left₀ hp.le ha.bounds.2 2))]
  exact hs.trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))

lemma expand_point {x y t R : ℝ} (ht : 0 ≤ t) (h₀ : 0 ≤ x) (hx : x ≤ H) (hy : |y| ≤ R) :
    (t*x-y)^4 ≤ t^4*x^4 - 4*t^3*(x^3*y) + (6*t^2*H^2+4*t*H*R+R^2)*y^2 := by
  have hH := h₀.trans hx
  have hR := (abs_nonneg _).trans hy
  have hh : -(x*y) ≤ H*R := (neg_le_abs _).trans (by
    rw [abs_mul,abs_of_nonneg h₀]; gcongr)
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h₀ hx 2) (by positivity : 0 ≤ t^2*y^2),
    mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ t*y^2),
    mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hy.trans (le_abs_self R))) (sq_nonneg y)]

lemma expand_fourth (ha : Path.Normalized a H β) (hp : 0 < score a k) :
    let t := score a k
    let r := radius a k
    (∑ i, vec k i^4) ≤ t^4*β^2 + 4*t^3*(β*√(H^2-β^2)*r) +
      (6*t^2*H^2+4*t*H*r+r^2)*r^2 := by
  let t := score a k
  let r := radius a k
  have he (i) : |residual a k i| ≤ r := by
    have h := component_le_length (residual a k) i
    rwa [length,residual_sq ha.unit,sqrt_sq (radius_nonneg _ _)] at h
  have hh := sum_le_sum (s := univ) fun i _ =>
    expand_point hp.le (ha.nonneg i) (ha.top i) (he i)
  have eq (i) : score a k*a i-residual a k i = vec k i := by
    simp [residual]
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,← dot_self_eq,residual_sq ha.unit,
    show ∑ i, a i^4 = β^2 from ha.moment] at hh
  refine hh.trans ?_
  dsimp only [r]
  linarith only [mul_le_mul_of_nonneg_left (cube_linear ha k)
    (by positivity : 0 ≤ score a k^3)]

end
end Halfspace.Two.Sel.Middle
