import Half.TestSparseArc

/-! # Rational powers and Gaussian heights on the sparse endpoint grid -/
namespace Halfspace.Two.Test
open Real
noncomputable section

def fineUnit (x : ℤ) := (x:ℝ)/1000000000000000000000000

def sineCheck (j : ℕ) (u f : ℤ) : Bool :=
  decide (0 < u ∧ 0 ≤ f ∧ 1000000000000*(3*u)^j ≤
    f^2*(3*j*1000000000000000000000000+u : ℤ)^j)

lemma sine_valid {j : ℕ} {u f : ℤ} (h : sineCheck j u f = true) :
    SineCap j (fineUnit u) (micro f) := by
  obtain ⟨hu,hf,he⟩ := of_decide_eq_true h
  have hh : (1000000000000:ℝ)*(3*(u:ℝ))^j ≤
      (f:ℝ)^2*(3*(j:ℝ)*1000000000000000000000000+u)^j := by exact_mod_cast he
  refine ⟨by unfold fineUnit; positivity,by unfold micro; positivity,?_⟩
  rw [show 3*fineUnit u = (3*(u:ℝ))/1000000000000000000000000 by unfold fineUnit; ring,
    show 3*(j:ℝ)+fineUnit u = (3*(j:ℝ)*1000000000000000000000000+u)/1000000000000000000000000
      by unfold fineUnit; ring,div_pow,div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold micro
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hh]

def lowerArg (c x r : ℤ) := max 0 ((c*x)/1000000-r)

lemma arg_floor (c x r : ℤ) :
    0 ≤ micro (lowerArg c x r) ∧
    micro (lowerArg c x r) ≤ max 0 (micro c*micro x-micro r) := by
  have he : ((c*x/1000000:ℤ):ℝ)*1000000 ≤ (c:ℝ)*x := by
    exact_mod_cast Int.ediv_mul_le (c*x) (by norm_num : (1000000:ℤ) ≠ 0)
  constructor
  · unfold micro lowerArg; positivity
  unfold lowerArg micro
  rw [Int.cast_max,Int.cast_zero,Int.cast_sub,← max_div_div_right (by norm_num),zero_div]
  exact max_le_max le_rfl (by linarith only [he])

lemma micro_le {x y : ℤ} (h : x ≤ y) : micro x ≤ micro y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

lemma fine_add_sq (a y w : ℤ) :
    fineUnit ((a*y+1000000*w)^2) = (micro a*micro y+micro w)^2 := by
  unfold fineUnit micro
  push_cast
  ring

lemma fine_sq_add (a y w : ℤ) :
    fineUnit ((a*y)^2+(1000000*w)^2) = (micro a*micro y)^2+(micro w)^2 := by
  unfold fineUnit micro
  push_cast
  ring

lemma grid_ends {x y : ℤ} (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 4500000) :
    0 ≤ micro x ∧ micro x ≤ micro y ∧ micro y ≤ 4.5 :=
  ⟨by unfold micro; positivity,micro_le hy,(micro_le hu).trans_eq (by norm_num [micro])⟩

end
end Halfspace.Two.Test
