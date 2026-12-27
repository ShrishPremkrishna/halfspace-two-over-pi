import Half.SelRect

/-! # Integrating one half of a cell in distance from its center -/

namespace Halfspace.Two.Sel.Middle
open MeasureTheory
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {H β x z : ℝ}

def sideSet (left : Bool) (a : Fin n → ℝ) (H β : ℝ) (k : Fin n → ℤ) :=
  Path.part a 2.8 β (1/(2*H)) 1.06 k ∩
    (if left then Set.Iic (score a k) else Set.Ioi (score a k))

def sideFun (left : Bool) (a : Fin n → ℝ) (H β : ℝ) (k : Fin n → ℤ) :=
  (sideSet left a H β k).indicator (excessAt a 2.8 β 1.06)

def along (left : Bool) (a : Fin n → ℝ) (H β : ℝ) (k : Fin n → ℤ) (x : ℝ) :=
  sideFun left a H β k (travel left (score a k) x)

def costAt (left : Bool) (a : Fin n → ℝ) (H β : ℝ) (k : Fin n → ℤ) :=
  if left then Path.left a 2.8 β (1/(2*H)) 1.06 k
  else Path.right a 2.8 β (1/(2*H)) 1.06 k

lemma side_measurable (left : Bool) (a : Fin n → ℝ) (H β : ℝ) (k : Fin n → ℤ) :
    MeasurableSet (sideSet left a H β k) := by
  unfold sideSet
  apply (Path.part_measurable a 2.8 β (1/(2*H)) 1.06 k).inter
  split
  · exact measurableSet_Iic
  exact measurableSet_Ioi

lemma along_int (ha : Path.Normalized a H β) (left : Bool) (k : Fin n → ℤ) :
    Integrable (along left a H β k) := by
  have hH := ha.positive.trans_le ha.bounds.2
  have hi : Integrable (sideFun left a H β k) :=
    ((excess_int a (by norm_num : (0:ℝ) < 2.8) ha.positive
      (by positivity : 0 < 1/(2*H)) 1.06).mono_set
        (show sideSet left a H β k ⊆ Set.Ioi (1/(2*H)) from fun _ h => h.1.1.1.1)
      ).integrable_indicator (side_measurable _ _ _ _ _)
  unfold along
  cases left
  · exact hi.comp_add_left (score a k)
  exact hi.comp_sub_left (score a k)

lemma along_total (left : Bool) (a : Fin n → ℝ) (H β : ℝ) (k : Fin n → ℤ) :
    costAt left a H β k = (∫ x in Set.Ioi (0:ℝ), along left a H β k x)/kappa := by
  have h : (∫ x, along left a H β k x) = ∫ z, sideFun left a H β k z := by
    cases left
    · exact integral_add_left_eq_self (sideFun false a H β k) (score a k)
    exact integral_sub_left_eq_self (sideFun true a H β k) volume (score a k)
  rw [← integral_Ici_eq_integral_Ioi,setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := along left a H β k) (s := Set.Ici 0) ?_,h,sideFun,integral_indicator
      (side_measurable _ _ _ _ _)]
  · cases left <;> rfl
  intro x hx
  have hx' : x < 0 := lt_of_not_ge hx
  unfold along sideFun
  apply Set.indicator_of_notMem
  intro hm
  have ht := hm.2
  cases left <;> simp only [travel,Bool.false_eq_true,↓reduceIte,Set.mem_Ioi,Set.mem_Iic] at ht <;>
    linarith

lemma travel_sq (left : Bool) (c x : ℝ) : (travel left c x-c)^2 = x^2 := by
  cases left <;> simp [travel]

lemma offset_end (ha : Path.Normalized a H β) (left : Bool)
    (hz : travel left (score a k) x ∈ Path.part a 2.8 β (1/(2*H)) 1.06 k) :
    x ≤ offsetAt 212 := by
  have hd : distSq a (travel left (score a k) x) ≤ 1.06^2 := (excess_near hz.1).2
  rw [distSq_split ha.unit,hz.2,← score,← radius_sq ha.unit,travel_sq] at hd
  norm_num [offsetAt]
  nlinarith [sq_nonneg (radius a k)]

end
end Halfspace.Two.Sel.Middle
