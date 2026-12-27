import Half.TestHighRoof

/-! # Integrating the two sides at the reflected endpoint -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {c s a w m b z C : ℝ}
  {r Z A : ℤ} {f : ℝ → ℝ}

lemma v_area (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : 0 < w) (hz : z < m) :
    (∫ t in (0:ℝ)..b, bell (m+w*|t-a|-z)) ≤ 2*bell (m-z)/((m-z)*w) := by
  let g := fun t : ℝ => bell (t*w-(z-m))
  let f := fun t : ℝ => bell (m+w*|t-a|-z)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hh (u v : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
      (∫ t in u..v, g t) ≤ bell (m-z)/((m-z)*w) := by
    have hp : m-z ≤ u*w-(z-m) := by linarith only [mul_nonneg hu hw.le]
    have hx : 0 < m-z := sub_pos.mpr hz
    exact (affine_tail (hx.trans_le hp) hv hw).trans
      ((div_le_div_of_nonneg_right (bell_anti hx.le hp) (mul_nonneg (hx.le.trans hp) hw.le)).trans
        (div_le_div_of_nonneg_left (bell_pos _).le (by positivity) (mul_le_mul_of_nonneg_right hp hw.le)))
  let d := min a b
  have hd : 0 ≤ d := le_min ha hb
  have h₁ : d ≤ a := min_le_left _ _
  have h₂ : d ≤ b := min_le_right _ _
  have hl : (∫ t in (0:ℝ)..d, f t) ≤ bell (m-z)/((m-z)*w) := by
    have he : (∫ t in (0:ℝ)..d, f t) = ∫ t in (0:ℝ)..d, g (a-t) := by
      apply integral_congr
      rw [Set.uIcc_of_le hd]
      intro t ht
      unfold f g
      rw [abs_of_nonpos (sub_nonpos.mpr (ht.2.trans h₁))]
      congr 1; ring
    rw [he,integral_comp_sub_left g a,sub_zero]
    exact hh _ _ (sub_nonneg.mpr h₁) (sub_le_self _ hd)
  have hr : (∫ t in d..b, f t) ≤ bell (m-z)/((m-z)*w) := by
    rcases le_total b a with h|h
    · unfold d
      rw [min_eq_right h,integral_same]
      exact div_nonneg (bell_pos _).le (mul_nonneg (sub_nonneg.mpr hz.le) hw.le)
    have he : (∫ t in d..b, f t) = ∫ t in d..b, g (t-a) := by
      apply integral_congr
      rw [Set.uIcc_of_le h₂]
      intro t ht
      unfold f g
      rw [abs_of_nonneg (sub_nonneg.mpr ((le_min le_rfl h).trans ht.1))]
      congr 1; ring
    rw [he,integral_comp_sub_right g a]
    exact hh _ _ (sub_nonneg.mpr (le_min le_rfl h)) (sub_le_sub_right h₂ _)
  change (∫ t in (0:ℝ)..b, f t) ≤ _
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 d) (hf.intervalIntegrable d b),
    mul_div_assoc,two_mul]
  exact add_le_add hl hr

lemma ArcInput.reflected (hi : ArcInput k r Z C f)
    (h : Roof ((r:ℝ)/10) c s a w m) (hq : 24 ≤ odds k) :
    √(mass k)*(∫ t in (1.31:ℝ)..π/2, f t) ≤
      C*(2*bell (m-micro Z)/((m-micro Z)*w)) := by
  let g := fun x : ℝ => bell (m+w*|x-a|-micro Z)
  have hp : 0 < mass k := by linarith only [hi.large]
  have hs := sqrt_pos.mpr hp
  have hf : Continuous fun t => C*g (√(mass k)*(π/2-t)) := by unfold g; fun_prop
  have hu : (1.31:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  have he := integral_mono_on hu (sub_arc hi.integ (by norm_num) hu le_rfl)
    (hf.intervalIntegrable _ _) (fun t ht => by
      have hn := h.endpoint hi.large hi.ratio hq (sub_nonneg.mpr ht.2)
        (by linarith only [ht.1,pi_lt_d6])
      rw [sub_sub_cancel] at hn
      exact hi.bound t ⟨by linarith only [ht.1],ht.2⟩ _
        (h.base.trans (le_add_of_nonneg_right (mul_nonneg h.slope.le (abs_nonneg _))))
        (.inr (by linarith only [ht.1])) hn)
  refine (mul_le_mul_of_nonneg_left he hs.le).trans ?_
  rw [integral_const_mul,integral_comp_sub_left (fun x => g (√(mass k)*x)) (π/2),
    sub_self,integral_comp_mul_left g hs.ne',mul_zero,smul_eq_mul,mul_left_comm,
    mul_inv_cancel_left₀ hs.ne']
  exact mul_le_mul_of_nonneg_left (v_area (mul_nonneg hs.le (sub_nonneg.mpr hu))
    h.center h.slope (by linarith only [hi.hi,h.base])) hi.pos

def ArcPrice (k : Fin n → ℤ) (z L : ℝ) : Prop :=
  ∀ {C : ℝ} {f : ℝ → ℝ}, 0 ≤ C → IntervalIntegrable f MeasureTheory.volume 0 (π/2) →
    Outside k z C f → √(mass k)*(∫ t in (0.4:ℝ)..π/2, f t) ≤ C*L*area

lemma price_arcs {L M E : ℝ} (hd : 308 ≤ mass k) (hq : 24 ≤ odds k)
    (hr : ∑ i, vec k i ^ 4 ≤ ((r:ℝ)/10)*mass k) (hz : 0 ≤ micro Z) (hz' : micro Z ≤ 1.3)
    (h : Roof ((r:ℝ)/10) c s a w m) (ht : Tiles r Z 400000 1310000 A)
    (hm : 17.55*atto A ≤ M) (he : bell (m-micro Z) ≤ E)
    (hp : 0 ≤ L) (hl : 2*E ≤ (1.25*L-M)*((m-micro Z)*w)) :
    ArcPrice k (micro Z) L := by
  intro C f hc hf hb
  have hi : ArcInput k r Z C f := ⟨hd,hr,hc,hz,hz',hf,hb⟩
  have hx : 2*bell (m-micro Z)/((m-micro Z)*w) ≤ 1.25*L-M := by
    rw [div_le_iff₀ (mul_pos (by linarith only [hz',h.base]) h.slope)]
    linarith only [he,hl]
  have hu : (1.31:ℝ) ≤ π/2 := by linarith only [pi_gt_three]
  rw [← integral_add_adjacent_intervals (sub_arc hf (by norm_num) (by norm_num) hu)
    (sub_arc hf (by norm_num) hu le_rfl),mul_add]
  linarith only [ht.total hi hm,hi.reflected h hq,mul_le_mul_of_nonneg_left hx hc,
    mul_le_mul_of_nonneg_left high_area (mul_nonneg hc hp)]

end
end Halfspace.Two.Test
