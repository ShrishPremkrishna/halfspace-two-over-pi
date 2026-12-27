import Half.TestNormalize

/-! # Covariance bounds from the energy, fourth moment and ones count -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {δ η p s R : ℝ}

lemma band_of_unit (h : ∀ v, dot (vec k) v = 0 → dot v v = 1 →
    1-δ ≤ tied k (fun x => lin v x ^ 2) ∧ tied k (fun x => lin v x ^ 2) ≤ 1+η) :
    Band k δ η := by
  intro v ho
  by_cases hv : v = 0
  · simp [hv,tied,ties]
  have hd := hat_pos hv
  have hh := h (hat v) (by rw [hat,dot_smul_right,ho,mul_zero]) (hat_self hv)
  have he : tied k (fun x => lin v x ^ 2) =
      dot v v * tied k (fun x => lin (hat v) x ^ 2) := by
    rw [← tied_mul]
    congr 1
    funext x
    rw [hat,lin_smul,mul_pow,inv_pow,sq_sqrt (dot_self_nonneg _)]
    have h₀ := sqrt_pos.mp hd
    field_simp
  rw [he,mul_comm (dot v v)]
  exact ⟨mul_le_mul_of_nonneg_right hh.1 (dot_self_nonneg _),
    mul_le_mul_of_nonneg_right hh.2 (dot_self_nonneg _)⟩

structure LightGeometry (k : Fin n → ℤ) (s R : ℝ) : Prop where
  large : 162 ≤ mass k
  max_sq : ∀ i, vec k i ^ 2 ≤ s * mass k
  fourth : ∑ i, vec k i ^ 4 ≤ R * mass k ^ 2
  ones : 0.52 * mass k ≤ ((univ.filter fun i => (k i).natAbs = 1).card : ℝ)
  s_pos : 0 ≤ s
  s_le : s ≤ 0.1
  R_pos : 0 ≤ R

lemma LightGeometry.pos (h : LightGeometry k s R) : 0 < mass k := by linarith only [h.large]

lemma LightGeometry.stop (h : LightGeometry k s R) : 6.551 ≤ endpointX k := by
  have hs : 12 ≤ √(mass k) := (le_sqrt (by norm_num) h.pos.le).mpr (by linarith only [h.large])
  unfold endpointX
  nlinarith only [hs,pi_gt_three]

def LightGeometry.arcs (h : LightGeometry k s R) :
    ArcData (unitBlock k) s R (mass k)⁻¹ (endpointX k) := by
  have hd := h.pos
  have he (i : Fin n) : unitBlock k i ^ 2 = vec k i ^ 2 / mass k := by
    change ((√(mass k))⁻¹ * vec k i)^2 = _
    rw [mul_pow,inv_pow,sq_sqrt hd.le,div_eq_inv_mul]
  refine ⟨hat_self (fun hz => hd.ne' (by simp [mass,hz])),h.s_pos,h.R_pos,?_,?_,
    univ.filter (fun i => (k i).natAbs = 1),by positivity,?_,?_,?_⟩
  · intro i
    rw [he,div_le_iff₀ hd]
    exact h.max_sq i
  · simp only [show (4:ℕ) = 2*2 from rfl,pow_mul,he,div_pow,← sum_div]
    rw [div_le_iff₀ (by positivity)]
    simp only [← pow_mul]; exact h.fourth
  · intro i hi
    have hi₀ := (mem_filter.mp hi).2
    have hi' : |vec k i| = 1 := by
      change |(k i : ℝ)| = 1
      rcases (show k i = 1 ∨ k i = -1 by omega) with hki|hki <;> norm_num [hki]
    rw [he,← sq_abs,hi',one_pow,one_div]
  · have hm := h.ones
    field_simp
    linarith only [hm,h.large]
  · rw [endpointX,mul_pow,sq_sqrt hd.le,inv_mul_cancel_left₀ hd.ne']
    nlinarith [pi_lt_d4,pi_pos]

theorem light_band (h : LightGeometry k s R) (he : EvenForm k)
    (hp : p ≤ normFactor k * prob k)
    (hδ : 1-p+7*s*R+allowance s ≤ δ) (hη : s+5.5*s^2+allowance s ≤ η) :
    Band k δ η := by
  apply band_of_unit
  intro v ho hv
  have hv' : dot (unitBlock k) v = 0 := by rw [unitBlock,hat_dot,ho,mul_zero]
  have hh := h.arcs.integrate (cuts h.s_le h.stop) hv hv'
  rw [normalized_phi h.pos he,normalized_second h.pos he] at hh
  constructor
  · apply le_of_mul_le_mul_right _ area_pos
    linarith only [hh.1,mul_le_mul_of_nonneg_right hp area_pos.le,
      mul_le_mul_of_nonneg_right hδ area_pos.le]
  · apply le_of_mul_le_mul_right _ area_pos
    linarith only [hh.2,mul_le_mul_of_nonneg_right hη area_pos.le]

end
end Halfspace.Two.Test
