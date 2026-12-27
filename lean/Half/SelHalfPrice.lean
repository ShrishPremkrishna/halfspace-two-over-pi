import Half.SelPriceScale
import Half.SelHalfAxis

/-! # The checker price bounds the normalized integral of either half-cell -/

namespace Halfspace.Two.Sel.Middle
open MeasureTheory
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {H β x : ℝ}
  {left : Bool} {p : Param} {l q y m t i : ℕ}

def Projections (left : Bool) (a : Fin n → ℝ) (H β : ℝ) (k : Fin n → ℤ) (m y q : ℕ) :=
  ∀ x : ℝ, 0 ≤ x → travel left (score a k) x ∈ Path.part a 2.8 β (1/(2*H)) 1.06 k →
    Projected m y q a (travel left (score a k) x) x

lemma along_rect (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hl : (l:ℝ)/A ≤ radius a k) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (hp : Projections left a H β k m y q)
    (ht : 140 ≤ t) (hc : spacing*t ≤ β*score a k) (hi : i < 212)
    (hx : offsetAt i ≤ x) (hx' : x ≤ offsetAt (i+1)) :
    along left a H β k x ≤ contribution p left l q y m t i := by
  unfold along sideFun
  have hq := qpos
  have hu : 0 ≤ loFrac t := by unfold loFrac; positivity
  have hv : 0 ≤ hiFrac t := by unfold hiFrac; positivity
  by_cases hz : travel left (score a k) x ∈ sideSet left a H β k
  · rw [Set.indicator_of_mem hz,excessAt,contribution]
    have hx₀ : 0 ≤ x := le_trans (by unfold offsetAt; positivity) hx
    exact mul_le_mul (knot_chord hd left ht hc hi hx hx')
      (rect_bound ha hz.1.2 hl (travel_sq left _ _) hx hm (hp x hx₀ hz.1))
      (le_max_right _ _) (by positivity)
  rw [Set.indicator_of_notMem hz,contribution]
  positivity

lemma along_stops (ha : Path.Normalized a H β) (hl : (l:ℝ)/A ≤ radius a k)
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (hp : Projections left a H β k m y q)
    (hx : offsetAt (stopOffset (rect l q y m) 212 0) < x) :
    along left a H β k x = 0 := by
  unfold along sideFun
  by_cases hz : travel left (score a k) x ∈ sideSet left a H β k
  · rcases (stop_rule (rect l q y m) 212 0).2 with he|he
    · rw [he,zero_add] at hx
      exact (hx.not_ge (offset_end ha left hz.1)).elim
    have hx₀ : 0 ≤ x := le_trans (by unfold offsetAt; positivity) hx.le
    have h := rect_bound ha hz.1.2 hl (travel_sq left _ _) hx.le hm (hp x hx₀ hz.1)
    rw [he,Nat.cast_zero,zero_div] at h
    rw [Set.indicator_of_mem hz,excessAt,le_antisymm h (le_max_right _ _),mul_zero]
  exact Set.indicator_of_notMem hz _

theorem half_price (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hl : (l:ℝ)/A ≤ radius a k) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (hp : Projections left a H β k m y q)
    (ht : 140 ≤ t) (hc : spacing*t ≤ β*score a k) :
    costAt left a H β k ≤ money (scalarPrice p left l q y m t) := by
  rw [along_total,div_le_iff₀ kappa_pos,mul_comm _ kappa]
  refine le_trans ?_ (price_sum _ _ _ _ _ _ _)
  have hs := stop_rule (rect l q y m) 212 0
  have h := upper_sum (u := 200) (j := 0) (N := stopOffset (rect l q y m) 212 0)
    (c := contribution p left l q y m t) (by norm_num)
    ((along_int ha left k).integrableOn) (by
      intro i hi x hx hx'
      rw [Nat.add_zero] at hx hx'
      exact along_rect ha hd hl hm hp ht hc (by omega) hx.le hx') (by
      intro x hx
      rw [Nat.add_zero] at hx
      exact along_stops ha hl hm hp hx)
  rwa [Nat.cast_zero,zero_div] at h

lemma unrestricted_price (ha : Path.Normalized a H β) (hd : Bounds p H β)
    {r : Row} (hr : Occupies p a β k r) (left : Bool)
    (ht : 140 ≤ t) (hc : spacing*t ≤ β*score a k) :
    costAt left a H β k ≤ money (unrestricted p left r t) :=
  half_price ha hd hr.lower (Or.inl rfl) (fun _ _ _ => unprojected _ _ _) ht hc

end
end Halfspace.Two.Sel.Middle
