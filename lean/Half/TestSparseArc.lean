import Half.TestSparseDelete

/-! # Normalized rectangles in the reflected coordinate -/
namespace Halfspace.Two.Test
open Real intervalIntegral
open MeasureTheory (volume)
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {x y z u t C E L : ℝ} {f : ℝ → ℝ}

def back (k : Fin n → ℤ) (x : ℝ) := π/2 - x/√(mass k)
def backArea (k : Fin n → ℤ) (f : ℝ → ℝ) (x y : ℝ) :=
  √(mass k)*(∫ t in back k y..back k x, f t)

lemma back_base (k : Fin n → ℤ) : back k 0 = π/2 := by simp [back]

lemma back_floor (hd : 308 ≤ mass k) : 1.31 ≤ back k 4.5 := by
  have hp : 0 < mass k := by linarith
  have he : 17.54 ≤ √(mass k) := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hl : 4.5/√(mass k) ≤ 0.26 := (div_le_iff₀ (sqrt_pos.mpr hp)).mpr (by linarith)
  unfold back
  linarith only [hl,pi_gt_d4]

lemma back_anti (k : Fin n → ℤ) (hx : x ≤ y) : back k y ≤ back k x :=
  sub_le_sub_left (div_le_div_of_nonneg_right hx (sqrt_nonneg _)) _

lemma back_part (hd : 308 ≤ mass k) (hi : IntervalIntegrable f volume 0 (π/2))
    (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 4.5) :
    IntervalIntegrable f volume (back k y) (back k x) :=
  sub_arc hi ((show (0:ℝ) ≤ 1.31 by norm_num).trans
    ((back_floor hd).trans (back_anti _ hu))) (back_anti _ hy)
    ((back_anti _ hx).trans_eq (back_base _))

lemma backArea_add (hd : 308 ≤ mass k) (hi : IntervalIntegrable f volume 0 (π/2))
    (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z) (hu : z ≤ 4.5) :
    backArea k f x z = backArea k f x y + backArea k f y z := by
  unfold backArea
  rw [← integral_add_adjacent_intervals (back_part hd hi (hx.trans hy) hz hu)
    (back_part hd hi hx hy (hz.trans hu)),mul_add,add_comm]

lemma back_cell (hd : 308 ≤ mass k) (hi : IntervalIntegrable f volume 0 (π/2))
    (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 4.5)
    (hb : ∀ u : ℝ, 0 ≤ u → u ≤ π/12 → x ≤ √(mass k)*u → √(mass k)*u ≤ y →
      f (π/2-u) ≤ C) : backArea k f x y ≤ (y-x)*C := by
  have hp : 0 < mass k := by linarith
  have he (t : ℝ) (ht : t ∈ Set.Icc (back k y) (back k x)) : f t ≤ C := by
    have hh := (back_floor hd).trans ((back_anti _ hu).trans ht.1)
    have ha := ht.2.trans ((back_anti _ hx).trans_eq (back_base _))
    have h₁ : x ≤ √(mass k)*(π/2-t) := by
      rw [mul_comm,← div_le_iff₀ (sqrt_pos.mpr hp)]
      unfold back at ht; linarith only [ht.2]
    have h₂ : √(mass k)*(π/2-t) ≤ y := by
      rw [mul_comm,← le_div_iff₀ (sqrt_pos.mpr hp)]
      unfold back at ht; linarith only [ht.1]
    simpa using hb _ (sub_nonneg.mpr ha) (by linarith only [hh,pi_lt_d6]) h₁ h₂
  refine (mul_le_mul_of_nonneg_left (integral_mono_on (back_anti _ hy)
    (back_part hd hi hx hy hu) intervalIntegrable_const he) (sqrt_nonneg _)).trans_eq ?_
  rw [integral_const,smul_eq_mul]
  unfold back
  field_simp
  ring

lemma end_baseline (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) (hu : 0 ≤ u) (ht : u ≤ π/12) :
    (√(mass k)*u*0.84)^2 ≤ distanceSq ((π/2-u) • vec k) := by
  have he := reflected_sum (k := k) hu (by norm_num : (1:ℝ) < 25) (reflect_four hu ht) ∅
    (by simp)
  norm_num at he
  have hn : 0 ≤ mass k := dot_self_nonneg _
  rw [mul_pow,mul_pow,sq_sqrt hn]
  linarith only [he,mul_le_mul_of_nonneg_right hr (sq_nonneg u),
    mul_nonneg hn (sq_nonneg u)]

lemma back_tail (hd : 308 ≤ mass k) (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k)
    (hi : IntervalIntegrable f volume 0 (π/2)) (hb : Outside k z C f) (hc : 0 ≤ C)
    (hz : z ≤ 1.3) (he : bell (4.5*0.84-z) ≤ E)
    (hl : E ≤ L*((4.5*0.84-z)*0.84)) :
    √(mass k)*(∫ t in (1.31:ℝ)..back k 4.5, f t) ≤ C*L := by
  have hp : 0 < mass k := by linarith
  have hs := sqrt_pos.mpr hp
  let g := fun x : ℝ => bell (x*0.84-z)
  have hf : Continuous fun t => C*g (√(mass k)*(π/2-t)) := by unfold g; fun_prop
  have hu := back_floor hd
  have hv : back k 4.5 ≤ π/2 := (back_anti _ (by norm_num : (0:ℝ) ≤ 4.5)).trans_eq (back_base _)
  have hh := integral_mono_on hu (sub_arc hi (by norm_num) hu hv) (hf.intervalIntegrable _ _)
    (fun t ht => by
      have hn := end_baseline hr (sub_nonneg.mpr (ht.2.trans hv))
        (by linarith only [ht.1,pi_lt_d6])
      rw [sub_sub_cancel] at hn
      have hx : 4.5 ≤ √(mass k)*(π/2-t) := by
        rw [mul_comm,← div_le_iff₀ hs]
        unfold back at ht; linarith only [ht.2]
      exact hb t ⟨by linarith only [ht.1],ht.2.trans hv⟩ _
        (by linarith only [hx]) (.inr (by linarith only [ht.1])) hn)
  refine (mul_le_mul_of_nonneg_left hh hs.le).trans ?_
  rw [integral_const_mul,integral_comp_sub_left (fun x => g (√(mass k)*x)) (π/2),
    integral_comp_mul_left g hs.ne',smul_eq_mul,mul_left_comm,mul_inv_cancel_left₀ hs.ne',
    back,sub_sub_cancel,mul_div_cancel₀ _ hs.ne']
  apply mul_le_mul_of_nonneg_left _ hc
  have hx : 4.5 ≤ √(mass k)*(π/2-1.31) := by
    rw [mul_comm,← div_le_iff₀ hs]
    unfold back at hu; linarith
  have hx' : 0 < 4.5*0.84-z := by linarith
  exact (affine_tail hx' hx (by norm_num)).trans
    ((div_le_iff₀ (by positivity)).mpr (he.trans hl))

end
end Halfspace.Two.Test
