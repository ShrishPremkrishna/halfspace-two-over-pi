import Half.TestOnes

/-! # Symmetric frequency windows and the final arc -/
namespace Halfspace.Two.Test
open Real MeasureTheory intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b v : Fin n → ℝ} {x y X D z H V W : ℝ} {cap : Bool}

def wave (b v : Fin n → ℝ) (z t : ℝ) := phi (t • b + z • v)
def window (b v : Fin n → ℝ) (z t : ℝ) := (wave b v z t + wave b v z (-t))/2

@[fun_prop] lemma continuous_wave (b v : Fin n → ℝ) (z : ℝ) :
    Continuous (wave b v z) := by
  unfold wave phi
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

@[fun_prop] lemma continuous_window (b v : Fin n → ℝ) (z : ℝ) :
    Continuous (window b v z) := by unfold window; fun_prop

lemma normalized_shift (hd : 0 < mass k) (he : EvenForm k) (v : Fin n → ℝ) (z : ℝ) :
    (∫ t in (0:ℝ)..endpointX k, window (unitBlock k) v z t) = shifted k v z * area := by
  let f := wave (unitBlock k) v z
  have hc : Continuous f := continuous_wave _ _ _
  have hc' : Continuous fun t => f (-t) := by fun_prop
  have hs := rescale hd (fun u => phi (u + z • v))
  change (∫ t in -(endpointX k)..endpointX k, f t) =
    √(mass k) * ∫ t in -(π/2)..π/2, product k v z t at hs
  have hh : (∫ t in (0:ℝ)..endpointX k, f (-t)) = ∫ t in -(endpointX k)..0, f t := by
    simp
  change (∫ t in (0:ℝ)..endpointX k, (f t+f (-t))/2) = _
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _),hh,add_comm,integral_add_adjacent_intervals
    (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _),hs,shifted_eq he]
  have h := scale_area hd
  field_simp
  linarith only [congrArg (fun a => a * ∫ t in -(π/2)..π/2, product k v z t) h]

lemma window_bound {t C : ℝ} (ht : 0 ≤ t)
    (h : ∀ r : ℝ, |r| = t → wave b v z r ≤ C) : window b v z t ≤ C := by
  unfold window
  linarith only [h t (abs_of_nonneg ht),h (-t) (by rw [abs_neg,abs_of_nonneg ht])]

def WindowTest (cap : Bool) (H V W x y z D : ℝ) : Prop :=
  D ≤ (max 0 (x*W-z))^2 ∨ region cap H V x y z D

lemma ShiftData.rectangle (h : ShiftData b v H V cap) (hr : Retained b W X)
    (hw : 0 < W) (hz : 0 ≤ z) (hz' : z ≤ 3.6) (hX : 7 ≤ X)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 7) (ht : WindowTest cap H V W x y z D) :
    (∫ t in x..y, window b v z t) ≤ (y-x)*exp (-D/2) := by
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  apply integral_mono_on hxy ((continuous_window _ _ _).intervalIntegrable _ _)
    (intervalIntegrable_const)
  intro t htx
  apply window_bound (hx.trans htx.1)
  intro r hr'
  by_cases hp : 0 < wave b v z r
  · have hD : D ≤ distanceSq (r • b + z • v) := by
      have hl : x ≤ |r| := hr'.symm ▸ htx.1
      have hu : |r| ≤ y := hr'.symm ▸ htx.2
      rcases ht with ht|ht
      · exact ht.trans (hr.squared hw h.dir hz (hu.trans (hy.trans hX)) hl)
      exact h.region hx hl hu hy hz hz' ht hp
    exact (le_abs_self _).trans ((distance_bound _).trans (exp_le_exp.mpr (by linarith only [hD])))
  exact (le_of_not_gt hp).trans (exp_pos _).le

def shiftTailCost (W z : ℝ) := exp (-(7*W-z)^2/2) / ((7*W-z)*W)

lemma Retained.last (h : Retained b W X) (hw : 0 < W) (hv : dot v v = 1)
    (hz : 0 ≤ z) (hX : 7 ≤ X) (hp : 0 < 7*W-z) :
    (∫ t in (7:ℝ)..X, window b v z t) ≤ shiftTailCost W z := by
  let f := fun t : ℝ => -(bell (t*W-z) / ((7*W-z)*W))
  let g := fun t : ℝ => (t*W-z) * bell (t*W-z) / (7*W-z)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    unfold f g
    convert (((bell_deriv (t*W-z)).comp t (((hasDerivAt_id' t).mul_const W).sub_const z)).div_const
      ((7*W-z)*W)).neg using 1
    · funext x; simp [div_eq_mul_inv,mul_comm]
    · field_simp
  have hg := (by unfold g; fun_prop : Continuous g).intervalIntegrable (μ := volume) 7 X
  refine (integral_mono_on hX ((continuous_window _ _ _).intervalIntegrable _ _) hg ?_).trans ?_
  · intro t ht
    have he : 7*W-z ≤ t*W-z := sub_le_sub (mul_le_mul_of_nonneg_right ht.1 hw.le) le_rfl
    refine le_trans ?_ (show bell (t*W-z) ≤ g t from
      (le_div_iff₀ hp).mpr (by linarith only [mul_le_mul_of_nonneg_left he (bell_pos (t*W-z)).le]))
    apply window_bound (by linarith [ht.1])
    intro r hr
    have hq := h.squared hw hv hz (hr.trans_le ht.2) hr.ge
    rw [max_eq_right (hp.le.trans he)] at hq
    exact (le_abs_self _).trans ((distance_bound _).trans (exp_le_exp.mpr (by linarith only [hq])))
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hg]
  have hb : f X ≤ 0 := neg_nonpos.mpr (div_nonneg (bell_pos _).le (by positivity))
  exact (sub_le_sub hb le_rfl).trans_eq (by simp [f,shiftTailCost,bell])

end
end Halfspace.Two.Test
