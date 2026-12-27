import Half.TestHighMean

/-! # Projected cubic cost in an interval of fourth ratios -/
namespace Halfspace.Two.Test.HighData
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {R l r s c p e : ℝ}
variable (h : HighData k R)
include h

lemma scale_cap (hc : 0 ≤ c) (hu : s ≤ 2*c*17.54)
    (hl : s*17.54-l ≤ c*17.54^2) : s*√(mass k)-l ≤ c*mass k := by
  have hh := mul_nonneg (sub_nonneg.mpr h.root)
    (show 0 ≤ c*(√(mass k)+17.54)-s by
      linarith only [hu,mul_le_mul_of_nonneg_left h.root hc])
  linarith only [hh,hl,congrArg (fun x => c*x) (sq_sqrt h.pos.le)]

lemma cost (hl : l ≤ R) (hr : R ≤ r) (hs : 1 ≤ s)
    (hu : r-1 ≤ s^2-s*50/877) (hc : 0 < c) (hc' : c^2+s*50/877 ≤ 1)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hm : 2*l ≤ s*17.54)
    (hv : (r-1)*((s*17.54-l)*2500/769129) ≤ (3*p)^2)
    (hw : 0.4^2*(s*50/877)^3*r ≤ (e*c^5)^2)
    (ho : dot (vec k) v = 0) (hd : dot v v = 1) :
    √(mass k)*|∫ t in (0:ℝ)..0.4, driftIntegrand k v t| ≤ (p+e+0.0045)*area := by
  have hn := h.pos
  have hb := h.cap hs ((sub_le_sub_right hr 1).trans hu)
  have hs' : 0 ≤ s := by linarith
  have hh := h.scale_cap (s := s) (l := 0) (c := s*50/877) (by positivity)
    (by linarith) (by linarith)
  rw [sub_zero] at hh
  have hc₀ (i) : (c*√(mass k))^2 ≤ mass k - vec k i ^ 2 := by
    rw [mul_pow,sq_sqrt hn.le]
    linarith only [hh,hb i,mul_le_mul_of_nonneg_right hc' hn.le]
  have h₁ : √(dot (cubicResidual k R) (cubicResidual k R)) ≤ 3*p*mass k := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,(projection_cost k hb h.fourth).trans ?_⟩
    let m := (s*17.54-l)*2500/769129
    have hm' : 0 ≤ m := by unfold m; linarith
    have hx : s*√(mass k)-R ≤ m*mass k :=
      (sub_le_sub_left hl _).trans (h.scale_cap hm' (by unfold m; linarith)
        (by unfold m; linarith))
    have hy := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h.lo)
    have hz := mul_le_mul_of_nonneg_right (sub_le_sub_right hr 1) (mul_nonneg hm' hn.le)
    change (r-1)*m ≤ _ at hv
    linarith only [mul_le_mul_of_nonneg_right hy hn.le,mul_le_mul_of_nonneg_right hz hn.le,
      mul_le_mul_of_nonneg_right hv (sq_nonneg (mass k))]
  have h₂ : ∑ i, vec k i ^ 10 ≤ (s*50/877)^3*r*(mass k)^4 := by
    have ht := tenth_cost k fun i => (hb i).trans hh
    rw [h.fourth] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hr
      (show 0 ≤ (s*50/877)^3*(mass k)^4 by positivity)]
  have ht : driftCost k R (c*√(mass k)) ≤ p+e := by
    unfold driftCost
    apply add_le_add
    · rw [div_le_iff₀ (by positivity)]; linarith only [h₁]
    rw [div_le_iff₀ (by positivity),mul_pow,
      show √(mass k)^5 = (mass k)^2 * √(mass k) by
        rw [pow_succ,show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hn.le]]
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (sum_nonneg fun _ _ => by positivity),mul_pow _ ((mass k)^2)]
    linarith only [h₂,mul_le_mul_of_nonneg_right hw (show 0 ≤ mass k ^ 4 by positivity)]
  have hi := (drift_inversion h.even v).integrable
  have ha := (h.angles.1.trans_le h.angles.2.1).le
  have hπ : (0.4:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  have hu' := h.angles.2.2.trans hπ
  have h₀ := central_drift hn h.even ho hd ha hu' (fun i => (h.limits i).2)
    (by positivity) hc₀ R
  rw [← integral_add_adjacent_intervals (sub_arc hi le_rfl ha hu')
    (sub_arc hi ha h.angles.2.2 hπ),add_mul (p+e)]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sqrt_nonneg _)).trans
    (by
      rw [mul_add]
      exact add_le_add (h₀.trans (mul_le_mul_of_nonneg_right ht area_pos.le)) (h.central_error hd))

end
end Halfspace.Two.Test.HighData
