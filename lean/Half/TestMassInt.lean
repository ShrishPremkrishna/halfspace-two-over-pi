import Half.TestFitInt

/-! # A shared lower bound for the mass after cancellation

All merges can use the same cutoff, fourth moment bound and exponential
tails. Only the inequalities involving block data need repeating.
-/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {k : Fin n → ℤ} {A : Aggregate}

structure MassPlan where
  x : ℤ
  y : ℤ
  K : ℤ
  p : ℤ
  r : ℤ

def tailGuard (m : MassPlan) (W : ℤ) : Bool :=
  decide (0 < m.x ∧ m.x ≤ 7000000 ∧ 0 < W ∧ 0 ≤ m.y ∧ 1000000*m.y ≤ m.x*W ∧
    0 ≤ m.K ∧ 0 < m.p ∧
    2000*m.p*m.x*W^2 + 1596*(upperExp (m.x^2)*W^2 + upperExp (m.y^2)*1000000000000)
      ≤ 1000*(2000000-m.K)*m.x*W^2)

private lemma exp_micro (x : ℤ) : bell (micro x) ≤ pico (upperExp (x^2)) := by
  have h := upperExp_valid (sq_nonneg x)
  rw [show pico (x^2) = micro x ^ 2 by unfold pico micro; push_cast; ring] at h
  exact h

lemma tail_valid {m : MassPlan} {W : ℤ} (hc : tailGuard m W = true) :
    0 < micro m.x ∧ micro m.x ≤ 7 ∧ 0 ≤ micro m.K ∧ 0 < micro m.p ∧
    micro m.p ≤ 1-micro m.K/2-0.798*(bell (micro m.x)/micro m.x +
      bell (micro m.x*micro W)/(micro m.x*micro W*micro W)) := by
  obtain ⟨hx,hu,hw,hy,ha,hK,hp,he⟩ := of_decide_eq_true hc
  have hb : micro m.y ≤ micro m.x * micro W := by
    have hh : 1000000*(m.y:ℝ) ≤ (m.x:ℝ)*W := by exact_mod_cast ha
    unfold micro
    linarith only [hh]
  have ht : bell (micro m.x*micro W) ≤ pico (upperExp (m.y^2)) := by
    refine le_trans ?_ (exp_micro m.y)
    rw [bell,bell,exp_le_exp]
    linarith only [pow_le_pow_left₀ (show 0 ≤ micro m.y by unfold micro; positivity) hb 2]
  have hh : 2000*(m.p:ℝ)*m.x*(W:ℝ)^2 +
      1596*((upperExp (m.x^2):ℝ)*W^2 + (upperExp (m.y^2):ℝ)*1000000000000) ≤
      1000*(2000000-(m.K:ℝ))*m.x*W^2 := by exact_mod_cast he
  refine ⟨by unfold micro; positivity,?_,by unfold micro; positivity,by unfold micro; positivity,?_⟩
  · unfold micro
    linarith only [show (m.x:ℝ) ≤ 7000000 by exact_mod_cast hu]
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right (exp_micro m.x) (by unfold micro; positivity))
      (div_le_div_of_nonneg_right ht (by unfold micro; positivity))) (by norm_num)) _)
  unfold micro pico
  field_simp
  linarith only [hh]

def momentGuard (A : Aggregate) (m : MassPlan) (B : ℤ) : Bool :=
  decide (0 ≤ B ∧ overSum A B = 0 ∧ (m.x*B)^2 ≤ 1570000^2*secondSum A ∧
    1000000*fourthSum A ≤ m.K*secondSum A^2)

lemma moment_valid (h : Represents A k) (hd : 0 < mass k) (hs : 7 ≤ endpointX k)
    {m : MassPlan} {W B : ℤ} (ht : tailGuard m W = true) (hc : momentGuard A m B = true) :
    MassTest k (micro W) (micro m.p) := by
  obtain ⟨hx,hu,hK,_,he⟩ := tail_valid ht
  obtain ⟨hb,hc,ha,hf⟩ := of_decide_eq_true hc
  have hm : ((m.x:ℝ)*B)^2 ≤ 1570000^2*(secondSum A:ℝ) := by exact_mod_cast ha
  have hh : 1000000*(fourthSum A:ℝ) ≤ (m.K:ℝ)*secondSum A^2 := by exact_mod_cast hf
  rw [h.squares] at hm hh
  rw [h.fourths] at hh
  refine ⟨micro m.x,micro m.K,hx,hu.trans hs,hK,?_,?_,he⟩
  · have hs' (i : Fin n) : unitBlock k i ^ 4 = vec k i ^ 4 / mass k ^ 2 := by
      change ((√(mass k))⁻¹ * vec k i)^4 = _
      rw [mul_pow,inv_pow,show √(mass k)^4 = mass k ^ 2 by
        rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hd.le],div_eq_inv_mul]
    simp only [hs',← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    unfold micro
    linarith only [hh]
  intro i
  rw [unit_abs,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h.cap hb hc i) hx.le).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (1.57:ℝ),sq_sqrt hd.le]
  unfold micro
  linarith only [hm]

end Halfspace.Two.Test
