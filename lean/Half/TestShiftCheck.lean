import Half.TestWindowInt

/-! # A table certificate for a shifted product

Each chunk has a starting and ending frequency in millionths, a total
area budget in attounits and a list of right endpoints with lower bounds
on squared distance in trillionths. Chunks can be proved independently.
-/
namespace Halfspace.Two.Test
open Real intervalIntegral
variable {n : ℕ} {k : Fin n → ℤ} {s : ShiftSpec} {b v : Fin n → ℝ} {X : ℝ}

def windows (s : ShiftSpec) (stop : ℤ) : List (ℤ × ℤ) → ℤ → ℤ → Bool
  | [], x, a => decide (x = stop ∧ 0 ≤ a)
  | (y,D)::l, x, a => windowGuard s x y D && windows s stop l y (a-costUnit x y D)

def Covers (s : ShiftSpec) (x y a : ℤ) : Prop :=
  ∀ {m : ℕ} {u w : Fin m → ℝ} {T : ℝ}, ShiftInput s u w T →
    (∫ t in micro x..micro y, window u w (micro s.z) t) ≤ atto a

lemma covers_of_windows {x y a : ℤ} (l : List (ℤ × ℤ))
    (hx : 0 ≤ x) (hc : windows s y l x a = true) : Covers s x y a := by
  intro m u w T hi
  induction l generalizing x a with
  | nil =>
    obtain ⟨rfl,ha⟩ := of_decide_eq_true hc
    rw [integral_same]
    unfold atto
    positivity
  | cons p l ih =>
    obtain ⟨z,D⟩ := p
    obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp hc
    have h₁ := hi.window hx hw
    have h₂ := ih (hx.trans (window_valid hw).1) hr
    have hf := continuous_window u w (micro s.z)
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable (micro x) (micro z))
      (hf.intervalIntegrable (micro z) (micro y))]
    refine (add_le_add h₁ h₂).trans_eq ?_
    unfold atto
    push_cast
    ring

lemma Covers.add {x y z a c : ℤ} (h : Covers s x y a) (h' : Covers s y z c) :
    Covers s x z (a+c) := by
  intro m u w T hi
  have hf := continuous_window u w (micro s.z)
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable (micro x) (micro y))
    (hf.intervalIntegrable (micro y) (micro z))]
  refine (add_le_add (h hi) (h' hi)).trans_eq ?_
  simp [atto,add_div]

def endShift (s : ShiftSpec) (a : ℤ) : Bool :=
  let t := 7*s.W-s.z
  let p := t*s.W
  decide (0 < s.W ∧ 0 < t ∧ 0 ≤ s.z ∧ s.z ≤ 3600000 ∧ 0 ≤ s.J ∧
    798*(a*p+1000000000000000000*upperExp (t^2)) ≤ 1000000000000000*s.J*p)

lemma endShift_valid {a : ℤ} (h : endShift s a = true) :
    0 < micro s.W ∧ 0 ≤ micro s.z ∧ micro s.z ≤ 3.6 ∧ 0 < 7*micro s.W - micro s.z ∧
    atto a + shiftTailCost (micro s.W) (micro s.z) ≤ micro s.J * area := by
  obtain ⟨hw,ht,hz,hz',hj,he⟩ := of_decide_eq_true h
  let t := 7*s.W-s.z
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hw' : (0:ℝ) < s.W := by exact_mod_cast hw
  have hq : 7*micro s.W - micro s.z = micro t := by unfold micro t; push_cast; ring
  rw [hq]
  refine ⟨by unfold micro; positivity,by unfold micro; positivity,?_,by unfold micro; positivity,?_⟩
  · have : (s.z:ℝ) ≤ 3600000 := by exact_mod_cast hz'
    unfold micro
    linarith
  have h₁ : shiftTailCost (micro s.W) (micro s.z) ≤ (upperExp (t^2):ℝ)/((t:ℝ)*s.W) := by
    rw [shiftTailCost,hq,show micro t ^ 2 = pico (t^2) by unfold micro pico; push_cast; ring]
    refine (div_le_div_of_nonneg_right (upperExp_valid (sq_nonneg t))
      (by unfold micro; positivity : 0 ≤ micro t*micro s.W)).trans_eq ?_
    unfold micro pico
    field_simp
    ring
  have h₂ : 798*((a:ℝ)*(t*s.W)+1000000000000000000*(upperExp (t^2):ℝ)) ≤
      1000000000000000*(s.J:ℝ)*(t*s.W) := by exact_mod_cast he
  have h₃ : (1000:ℝ)/798 ≤ area := by
    apply le_of_sq_le_sq _ area_pos.le
    rw [area,sq_sqrt (by positivity)]
    linarith only [pi_gt_d6]
  refine (add_le_add le_rfl h₁).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left h₃ (by unfold micro; positivity : 0 ≤ micro s.J)))
  unfold micro atto
  field_simp
  linarith only [h₂]

theorem checked_shift {a : ℤ} (he : EvenForm k) (hd : 0 < mass k) (hX : 7 ≤ endpointX k)
    (hc : Covers s 0 7000000 a) (hg : endShift s a = true)
    (hr : Retained (unitBlock k) (micro s.W) (endpointX k))
    (h : ShiftData (unitBlock k) v (micro s.H) (micro s.V) s.cap) :
    shifted k v (micro s.z) ≤ micro s.J := by
  obtain ⟨hw,hz,hz',ht,ha⟩ := endShift_valid hg
  have hi : ShiftInput s (unitBlock k) v (endpointX k) := ⟨h,hr,hw,hz,hz',hX⟩
  have h₁ := hc hi
  rw [show micro 0 = 0 by norm_num [micro],show micro 7000000 = 7 by norm_num [micro]] at h₁
  have h₂ := hr.last hw h.dir hz hX ht
  have hf := continuous_window (unitBlock k) v (micro s.z)
  apply le_of_mul_le_mul_right _ area_pos
  rw [← normalized_shift hd he,← integral_add_adjacent_intervals (hf.intervalIntegrable 0 7)
    (hf.intervalIntegrable 7 (endpointX k))]
  exact (add_le_add h₁ h₂).trans ha

end Halfspace.Two.Test
