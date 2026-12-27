import Half.SelHalfPrice

/-! # Directional projections for the two incident half-cells of a short edge -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k j : Fin n → ℤ} {H β x z : ℝ}
  {p : Param} {r s : Row} {q y M X : ℕ}

lemma projected_edge (ha : Path.Normalized a H β)
    (hz : z ∈ Path.part a 2.8 β (1/(2*H)) 1.06 k)
    (hm : mass (j-k) = M) (hm' : 0 < M) (hq : (q:ℝ)/A-1 ≤ frontQ a k j M)
    (h : (y:ℝ)/A*x ≤ (score a j-score a k)*(z-score a k)) :
    Projected M y q a z x := by
  have hp : 0 < mass (j-k) := by rw [hm]; exact_mod_cast hm'
  obtain ⟨hu,hv⟩ := project_product (excess_near hz.1).1.2 hp
  refine ⟨_,hu,?_,?_⟩
  · refine le_trans ?_ (le_abs_self _)
    rw [edge_component ha.unit hz.2 hp,hm]
    exact add_le_add hq (div_le_div_of_nonneg_right h (by positivity))
  rw [exp_add,hm,exp_natCast_mul] at hv
  rw [hm]
  exact hv

namespace Pair
variable (e : Pair p a H β k j r s M)
include e

lemma outgoing (hy : (y:ℝ)/A ≤ score a j-score a k)
    (hc : Compatible r s M X (frontQ a k j M) (frontQ a j k M)) :
    Projections false a H β k M y (facing r s M X) := by
  intro x hx hz
  apply projected_edge e.norm hz e.mass_eq e.mass_pos hc.front
  rw [show travel false (score a k) x-score a k = x by simp [travel]]
  exact mul_le_mul_of_nonneg_right hy hx

lemma incoming (hy : (y:ℝ)/A ≤ score a j-score a k)
    (hc : Compatible r s M X (frontQ a k j M) (frontQ a j k M)) :
    Projections true a H β j M y (facing s r M X) := by
  intro x hx hz
  apply projected_edge e.norm hz e.reversed_mass e.mass_pos hc.back
  refine (mul_le_mul_of_nonneg_right hy hx).trans_eq ?_
  simp only [travel,↓reduceIte]
  ring

end Pair
end
end Halfspace.Two.Sel.Middle
