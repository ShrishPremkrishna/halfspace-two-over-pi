import Half.SelFloorPoint

/-! # The integrated floor price on a moment subinterval -/

namespace Halfspace.Two.Sel.Middle
open Real MeasureTheory Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {H β x : ℝ} {b B U i : ℕ}

def firstIndex (U b B : ℕ) := b*1000/firstCap U B

lemma first_index_pos (hl : 200 ≤ U) (hu : U ≤ 550) (hb : 40 ≤ b) (hB : b ≤ B) :
    1 ≤ firstIndex U b B := by
  have hc := cap_pos hl (hb.trans hB)
  have ht : firstCap U B ≤ 2*U := min_le_left _ _
  exact (Nat.le_div_iff_mul_le (by omega : 0 < firstCap U B)).mpr (by omega)

lemma first_index_le (ha : Path.Normalized a H β) (hH : H ≤ (U:ℝ)/1000)
    (hB : β ≤ (B:ℝ)/1000) (hl : (b:ℝ)/1000 ≤ β)
    (hx : 1/(2*H) < x) (hp : 0 < product a x) :
    (firstIndex U b B:ℝ)/(1000*β) ≤ x := by
  have hh := ha.positive.trans_le ha.bounds.2
  have hx₀ := (by positivity : 0 < 1/(2*H)).trans hx
  have h₁ := first_pos ha hH hB hx hp
  have hc : 0 < (firstCap U B:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (firstCap U B:ℝ)*x) hx₀.le
  have hb := ha.positive
  rw [div_le_iff₀ (by positivity)]
  refine (down_le _ _).trans ?_
  rw [div_le_iff₀ hc,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hl,mul_le_mul_of_nonneg_left h₁ hb.le]

def floorRect (a₂ b B i : ℕ) := baseWeight (i*10000/2800)*floorValue a₂ b B i

lemma floor_rectangle (ha : Path.Normalized a H β) (hH : H ≤ (U:ℝ)/1000)
    (hB : β ≤ (B:ℝ)/1000) (hb : 0 < b) (hl : (b:ℝ)/1000 ≤ β)
    (hx : 1/(2*H) < x) (hi : 1 ≤ i) (hx₁ : (i:ℝ)/(1000*β) < x)
    (hx₂ : x ≤ ((i+1:ℕ):ℝ)/(1000*β)) :
    floorAt a 2.8 β 1.06 x ≤ (floorRect (firstCap U B) b B i:ℝ)/Q/E/2.8^2 := by
  have hp := ha.positive
  rw [div_lt_iff₀ (by positivity)] at hx₁
  rw [le_div_iff₀ (by positivity)] at hx₂
  have hj : 0 < i*10000/2800 := (Nat.le_div_iff_mul_le (by decide : 0 < 2800)).mpr (by omega)
  have h₁ : (i:ℝ)/1000 ≤ β*x := by linarith only [hx₁]
  have h₂ : β*x ≤ ((i+1:ℕ):ℝ)/1000 := by linarith only [hx₂]
  have h₃ : ((i*10000/2800:ℕ):ℝ)/10000 ≤ β*x/2.8 := by
    have h := down_le (i*10000) 2800
    push_cast at h
    field_simp
    linarith only [h,h₁]
  have hq := qpos
  have he := epos
  have hm := (weight_anti (by positivity) h₃).trans (baseWeight_up _ hj)
  refine (mul_le_mul (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (2.8:ℝ)^2))
    (floor_point ha hH hB hb hl hx h₁ h₂) (le_min (exp_pos _).le (le_max_right _ _))
    (by positivity)).trans_eq ?_
  rw [floorRect,Nat.cast_mul]
  ring

lemma floor_sum (ha : Path.Normalized a H β) (hH : H ≤ (U:ℝ)/1000)
    (hB : β ≤ (B:ℝ)/1000) (hb : 40 ≤ b) (hl : (b:ℝ)/1000 ≤ β)
    (hfi : 1 ≤ firstIndex U b B) :
    let j := firstIndex U b B
    let c := fun k => floorRect (firstCap U B) b B (k+j)
    (∫ x in Set.Ioi (1/(2*H)), floorAt a 2.8 β 1.06 x) ≤
      (sumN (2800-j) c:ℝ)/Q/E/2.8^2/(1000*β) := by
  let j := firstIndex U b B
  let c := fun k => floorRect (firstCap U B) b B (k+j)
  let f := (Set.Ioi (1/(2*H))).indicator (floorAt a 2.8 β 1.06)
  have hp := ha.positive
  have hh := hp.trans_le ha.bounds.2
  have hi : Integrable f := (floor_int a (by norm_num : (0:ℝ) < 2.8) hp
    (by positivity : 0 < 1/(2*H)) 1.06).integrable_indicator measurableSet_Ioi
  have he : (∫ x in Set.Ioi (1/(2*H)), floorAt a 2.8 β 1.06 x) =
      ∫ x in Set.Ioi (j/(1000*β)), f x := by
    rw [← integral_indicator measurableSet_Ioi,← integral_Ici_eq_integral_Ioi]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_cases hu : 1/(2*H) < x
    · rw [show f x = floorAt a 2.8 β 1.06 x from Set.indicator_of_mem (show x ∈ Set.Ioi (1/(2*H)) from hu) _]
      have hn : product a x ≤ 0 := not_lt.mp fun h => hx (first_index_le ha hH hB hl hu h)
      rw [floorAt,max_eq_right hn,min_eq_right (show 0 ≤ dropCost (1.06^2) from (exp_pos _).le),mul_zero]
    exact Set.indicator_of_notMem hu _
  have hq := qpos
  have he' := epos
  rw [he]
  refine le_trans (upper_sum (j := j) (N := 2800-j) (u := 1000*β)
    (c := fun i => (c i:ℝ)/Q/E/2.8^2) (by positivity) hi.integrableOn ?_ ?_) (le_of_eq ?_)
  · intro i _ x hx₁ hx₂
    by_cases hu : 1/(2*H) < x
    · rw [show f x = floorAt a 2.8 β 1.06 x from Set.indicator_of_mem hu _]
      exact floor_rectangle ha hH hB (by omega) hl hu (hfi.trans (Nat.le_add_left _ _)) hx₁ hx₂
    rw [show f x = 0 from Set.indicator_of_notMem hu _]
    positivity
  · intro x hx
    by_cases hu : 1/(2*H) < x
    · rw [show f x = floorAt a 2.8 β 1.06 x from Set.indicator_of_mem hu _]
      have hj : (2800:ℝ) ≤ ((2800-j+j:ℕ):ℝ) := by
        exact_mod_cast (show 2800 ≤ 2800-j+j by omega)
      rw [div_lt_iff₀ (by positivity)] at hx
      have ht : ¬(0 < β*x/2.8 ∧ β*x/2.8 < 1) := by
        intro h
        have hh' := (div_lt_one (by norm_num : (0:ℝ) < 2.8)).mp h.2
        linarith only [hj,hx,hh']
      rw [floorAt,kernel,Sel.weight,ite_eq_right ht,zero_div,zero_mul]
    exact Set.indicator_of_notMem hu _
  · simp only [sumN_cast,← sum_div]
    rfl

lemma weak_scale {s : ℕ} (hb : 0 < b) (hl : (b:ℝ)/1000 ≤ β) :
    (s:ℝ)/Q/E/2.8^2/(1000*β) ≤
      kappa*((ceilQ (s*A*A) (E*2800^2*b*797884):ℝ)/Q) := by
  have hq := qpos
  have he := epos
  have hp : 0 < β := by linarith [show 0 < (b:ℝ) by positivity]
  refine le_trans ?_ (mul_le_mul kappa_bounds.1
    (div_le_div_of_nonneg_right (le_up _ _) hq.le) (by positivity) kappa_pos.le)
  push_cast
  norm_num only [A,Nat.cast_ofNat]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) s)]

theorem weak_credit (ha : Path.Normalized a H β) (hH : H ≤ (U:ℝ)/1000)
    (hB : β ≤ (B:ℝ)/1000) (hb : 40 ≤ b) (hl : (b:ℝ)/1000 ≤ β)
    (hu : U ≤ 550) (h₀ : 200 ≤ U) :
    (∫ x in Set.Ioi (1/(2*H)), floorAt a 2.8 β 1.06 x) ≤ kappa*((weak U b B:ℝ)/Q) := by
  have h : b ≤ B := by exact_mod_cast (show (b:ℝ) ≤ B by linarith)
  exact (floor_sum ha hH hB hb hl (first_index_pos h₀ hu hb h)).trans
    (weak_scale (b := b) (by omega) hl)

end
end Halfspace.Two.Sel.Middle
