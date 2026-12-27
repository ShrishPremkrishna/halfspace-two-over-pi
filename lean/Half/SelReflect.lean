import Half.SelPairPrice

/-! # Integrating reflected rectangles -/

namespace Halfspace.Two.Sel
open Real MeasureTheory
noncomputable section

def both (f : ℝ → ℝ) (c x : ℝ) := f (c-x)+f (c+x)

lemma both_int {f : ℝ → ℝ} (hf : Integrable f) (c l r : ℝ) :
    IntervalIntegrable (both f c) volume l r := by
  have hi (x y : ℝ) : IntervalIntegrable f volume x y := ⟨hf.integrableOn,hf.integrableOn⟩
  have hl := (hi (c-l) (c-r)).comp_sub_left c
  have hr := (hi (c+l) (c+r)).comp_add_left c
  simp only [sub_sub_cancel] at hl
  simp only [add_sub_cancel_left] at hr
  exact hl.add hr

lemma both_total {f : ℝ → ℝ} {c R : ℝ} (hf : Integrable f) (hr : 0 ≤ R)
    (hs : ∀ z, R < |z-c| → f z = 0) :
    (∫ x in (0:ℝ)..R, both f c x) = ∫ z, f z := by
  have hi (x y : ℝ) : IntervalIntegrable f volume x y := ⟨hf.integrableOn,hf.integrableOn⟩
  have hl := (hi c (c-R)).comp_sub_left c
  have hu := (hi c (c+R)).comp_add_left c
  simp only [sub_self, sub_sub_cancel] at hl
  simp only [sub_self, add_sub_cancel_left] at hu
  unfold both
  rw [intervalIntegral.integral_add hl hu, intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_add_left, sub_zero, add_zero,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  exact hs _ (lt_of_not_ge fun h => hz ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩)

lemma reflected_sum {f : ℝ → ℝ} {c d t : ℝ} {cost : ℕ → ℕ} {s N : ℕ}
    (hf : Integrable f) (hd : 0 ≤ d)
    (hw : ∀ z, (N:ℝ)*d < |z-c| → f z = 0)
    (hb : ∀ i < N, ∀ x ∈ Set.Icc ((i:ℝ)*d) (((i:ℝ)+1)*d),
      t * both f c x ≤ (cost i:ℝ)/s) :
    t*(∫ z, f z) ≤ d * (((List.range N).map cost).sum:ℝ)/s := by
  have hi (u v) := (both_int hf c u v).const_mul t
  have hstep (i : ℕ) (h : i < N) :
      (∫ x in (i:ℝ)*d..(↑(i+1:ℕ):ℝ)*d, t*both f c x) ≤ d * (cost i:ℝ)/s := by
    rw [Nat.cast_add, Nat.cast_one]
    refine (intervalIntegral.integral_mono_on (by linarith : (i:ℝ)*d ≤ (i+1)*d)
      (hi _ _) (continuous_const.intervalIntegrable _ _) (hb i h)).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hh := Finset.sum_le_sum (s := Finset.range N) fun i h => hstep i (Finset.mem_range.mp h)
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i:ℝ)*d)
    (fun _ _ => hi _ _), Nat.cast_zero, zero_mul, intervalIntegral.integral_const_mul,
    both_total hf (by positivity) hw, ← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum] at hh
  have he (m : ℕ) : ∑ i ∈ Finset.range m, cost i = ((List.range m).map cost).sum := by
    induction m with
    | zero => simp
    | succ m ih => simp [Finset.sum_range_succ, List.range_succ, ih]
  rwa [he] at hh

end
end Halfspace.Two.Sel
