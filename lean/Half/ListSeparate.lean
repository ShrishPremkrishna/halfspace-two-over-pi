import Half.ListRegion

/-! # Separation of the two signed shifts on retained coordinates

Subtract the two errors before estimating either wave. Their common
translation cancels, and any nonzero period costs at least π. -/
namespace Halfspace.Two.Test.Separated
open Real Finset intervalIntegral
variable {n : ℕ} {b v : Fin n → ℝ} {x y t X W z H V D S : ℝ} {cap : Bool}

private lemma signed_gap {a u r : ℝ} (m l : ℤ) (ha : X*|a| ≤ π/2)
    (hr : 0 ≤ r) (ht : r ≤ t) (he : r+t ≤ X) :
    2*r*|a| ≤ |(t*a+u-π*m)-(-t*a+u-π*l)| := by
  rw [show t*a+u-π*m-(-t*a+u-π*l) = 2*t*a-π*((m-l:ℤ):ℝ) by push_cast; ring]
  have ht' := hr.trans ht
  have hab : |2*t*a| = 2*t*|a| := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
  by_cases hm : m-l = 0
  · rw [hm,Int.cast_zero,mul_zero,sub_zero,hab]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hh : π ≤ |π*((m-l:ℤ):ℝ)| := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact le_mul_of_one_le_right pi_pos.le (by exact_mod_cast Int.one_le_abs hm)
  have h := abs_sub (2*t*a) (2*t*a-π*((m-l:ℤ):ℝ))
  rw [sub_sub_cancel,hab] at h
  linarith only [h,ha,hh,mul_le_mul_of_nonneg_right he (abs_nonneg a)]

lemma separate (hr : Retained b W X) (hX : 10 ≤ X)
    (hx : 0 ≤ x) (hy : y ≤ 7) (hl : x ≤ t) (hu : t ≤ y) :
    (min x (10-y)*W)^2 ≤ max (distanceSq (t • b + z • v)) (distanceSq (-t • b + z • v)) := by
  let r := min x (10-y)
  let A := t • b + z • v
  let B := -t • b + z • v
  let a := A - π • vec (nearest A)
  let c := B - π • vec (nearest B)
  have h (i : Fin n) (hi : i ∈ hr.subset) : 2*r^2*b i^2 ≤ a i^2+c i^2 := by
    have h₁ : 2*r*|b i| ≤ |a i-c i| := signed_gap (u := z*v i) (nearest A i) (nearest B i)
      (hr.short i hi) (le_min hx (by linarith)) ((min_le_left _ _).trans hl)
      (by linarith only [min_le_right x (10-y),hu,hX])
    have h₂ := pow_le_pow_left₀ (by unfold r; have : 0 ≤ 10-y := (by linarith); positivity) h₁ 2
    rw [sq_abs,mul_pow,sq_abs] at h₂
    linarith only [h₂,sq_nonneg (a i+c i)]
  have hh : 2*(r*W)^2 ≤ dot a a + dot c c := by
    rw [dot_self_eq,dot_self_eq,← sum_add_distrib,mul_pow,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hr.weight (by positivity : 0 ≤ 2*r^2)).trans ?_
    rw [mul_sum]
    exact (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  change (r*W)^2 ≤ max (dot a a) (dot c c)
  linarith only [hh,le_max_left (dot a a) (dot c c),le_max_right (dot a a) (dot c c)]

lemma Data.rectangle (h : Data b v H V cap) (hr : Retained b W X)
    (hw : 0 < W) (hz : 0 ≤ z) (hz' : z ≤ 3.6) (hX : 10 ≤ X)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 7) (ht : WindowTest cap H V W x y z D)
    (hs : S ≤ (min x (10-y)*W)^2) :
    (∫ t in x..y, window b v z t) ≤ (y-x)*((exp (-D/2)+exp (-(max D S)/2))/2) := by
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  apply integral_mono_on hxy ((continuous_window _ _ _).intervalIntegrable _ _) intervalIntegrable_const
  intro t htx
  have hwave (r : ℝ) (hr' : |r| = t) (U : ℝ) (hU : U ≤ distanceSq (r • b + z • v)) :
      wave b v z r ≤ exp (-(max D U)/2) := by
    by_cases hp : 0 < wave b v z r
    · have hD : D ≤ distanceSq (r • b + z • v) := by
        have hl : x ≤ |r| := hr'.symm ▸ htx.1
        have hu : |r| ≤ y := hr'.symm ▸ htx.2
        rcases ht with ht|ht
        · exact ht.trans (hr.squared hw h.dir hz (by linarith) hl)
        exact h.region hx hl hu hy hz hz' ht hp
      exact (le_abs_self _).trans ((distance_bound _).trans
        (exp_le_exp.mpr (by linarith only [max_le hD hU])))
    exact (le_of_not_gt hp).trans (exp_pos _).le
  have ha := abs_of_nonneg (hx.trans htx.1)
  have hb : |-t| = t := by rw [abs_neg,ha]
  have base (r : ℝ) (hr' : |r| = t) : wave b v z r ≤ exp (-D/2) :=
    (hwave r hr' _ le_rfl).trans (exp_le_exp.mpr (by
      linarith only [le_max_left D (distanceSq (r • b + z • v))]))
  unfold window
  rcases le_max_iff.mp (hs.trans (separate (v := v) (z := z) hr hX hx hy htx.1 htx.2)) with h₁|h₂
  · linarith only [hwave t ha S h₁,base (-t) hb]
  · linarith only [hwave (-t) hb S h₂,base t ha]

end Halfspace.Two.Test.Separated
