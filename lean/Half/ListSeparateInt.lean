import Half.ListSeparate

/-! # Integer checker for the separated shift tables -/
namespace Halfspace.Two.Test.Separated
open Real intervalIntegral
variable {n : ℕ} {k : Fin n → ℤ} {s : ShiftSpec} {b v : Fin n → ℝ} {X : ℝ}

def charge (x y D S : ℤ) := (costUnit x y D + costUnit x y (max D S) + 1)/2

def guard (s : ShiftSpec) (x y D S : ℤ) :=
  windowGuard s x y D && decide (S*1000000000000 ≤ (min x (10000000-y)*s.W)^2)

lemma guard_valid {x y D S : ℤ} (h : guard s x y D S = true) :
    pico S ≤ (min (micro x) (10-micro y)*micro s.W)^2 := by
  have hs : (S:ℝ)*1000000000000 ≤ (((min x (10000000-y):ℤ):ℝ)*s.W)^2 := by
    exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rw [Int.cast_min,Int.cast_sub,Int.cast_ofNat] at hs
  have hm : min (micro x) (10-micro y) = min (x:ℝ) (10000000-y)/1000000 := by
    rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000)]
    unfold micro
    congr 1
    ring
  rw [hm]
  unfold micro pico
  linarith only [hs]

structure ShiftInput {n : ℕ} (s : ShiftSpec) (b v : Fin n → ℝ) (X : ℝ) where
  data : Data b v (micro s.H) (micro s.V) s.cap
  retained : Retained b (micro s.W) X
  pos : 0 < micro s.W
  lo : 0 ≤ micro s.z
  hi : micro s.z ≤ 3.6
  stop : 10 ≤ X

lemma ShiftInput.window {n : ℕ} {s : ShiftSpec} {b v : Fin n → ℝ} {X : ℝ} {x y D S : ℤ}
    (h : ShiftInput s b v X) (hx : 0 ≤ x) (hc : guard s x y D S = true) :
    (∫ t in micro x..micro y, window b v (micro s.z) t) ≤ atto (charge x y D S) := by
  obtain ⟨hxy,hy,hd,ht⟩ := window_valid (Bool.and_eq_true_iff.mp hc).1
  have h₁ : micro x ≤ micro y := div_le_div_of_nonneg_right (by exact_mod_cast hxy) (by norm_num)
  have h₂ : micro y ≤ 7 := by
    have he : (y:ℝ) ≤ 7000000 := by exact_mod_cast hy
    unfold micro
    linarith
  refine (h.data.rectangle h.retained h.pos h.lo h.hi h.stop
    (by unfold micro; positivity) h₁ h₂ ht (guard_valid hc)).trans ?_
  have hu := upperExp_valid (hd.trans (le_max_left D S))
  rw [show pico (max D S) = max (pico D) (pico S) by
    unfold pico; rw [Int.cast_max,max_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000000)]] at hu
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (upperExp_valid hd) hu) (by norm_num : (0:ℝ) ≤ 2)) (sub_nonneg.mpr h₁)).trans ?_
  have hi : costUnit x y D + costUnit x y (max D S) ≤ 2 * charge x y D S := by
    unfold charge
    omega
  have hi' : (costUnit x y D:ℝ) + costUnit x y (max D S) ≤ 2 * (charge x y D S:ℝ) := by
    exact_mod_cast hi
  unfold costUnit at hi'
  push_cast at hi'
  unfold micro pico atto
  linarith only [hi']

def windows (s : ShiftSpec) (stop : ℤ) : List (ℤ × ℤ × ℤ) → ℤ → ℤ → Bool
  | [], x, a => decide (x = stop ∧ 0 ≤ a)
  | (y,D,S)::l, x, a => guard s x y D S && windows s stop l y (a-charge x y D S)

def Covers (s : ShiftSpec) (x y a : ℤ) : Prop :=
  ∀ {m : ℕ} {u w : Fin m → ℝ} {T : ℝ}, ShiftInput s u w T →
    (∫ t in micro x..micro y, window u w (micro s.z) t) ≤ atto a

lemma covers_of_windows {x y a : ℤ} (l : List (ℤ × ℤ × ℤ))
    (hx : 0 ≤ x) (hc : windows s y l x a = true) : Covers s x y a := by
  intro m u w T hi
  induction l generalizing x a with
  | nil =>
    obtain ⟨rfl,ha⟩ := of_decide_eq_true hc
    rw [integral_same]
    unfold atto
    positivity
  | cons p l ih =>
    obtain ⟨z,D,S⟩ := p
    obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp hc
    have h₁ := hi.window hx hw
    have h₂ := ih (hx.trans (window_valid (Bool.and_eq_true_iff.mp hw).1).1) hr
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

theorem checked_shift {a : ℤ} (he : EvenForm k) (hd : 0 < mass k) (hX : 10 ≤ endpointX k)
    (hc : Covers s 0 7000000 a) (hg : endShift s a = true)
    (hr : Retained (unitBlock k) (micro s.W) (endpointX k))
    (h : Data (unitBlock k) v (micro s.H) (micro s.V) s.cap) :
    shifted k v (micro s.z) ≤ micro s.J := by
  obtain ⟨hw,hz,hz',ht,ha⟩ := endShift_valid hg
  have hi : ShiftInput s (unitBlock k) v (endpointX k) := ⟨h,hr,hw,hz,hz',hX⟩
  have h₁ := hc hi
  rw [show micro 0 = 0 by norm_num [micro],show micro 7000000 = 7 by norm_num [micro]] at h₁
  have h₂ := hr.last hw h.dir hz (by linarith) ht
  have hf := continuous_window (unitBlock k) v (micro s.z)
  apply le_of_mul_le_mul_right _ area_pos
  rw [← normalized_shift hd he,← integral_add_adjacent_intervals (hf.intervalIntegrable 0 7)
    (hf.intervalIntegrable 7 (endpointX k))]
  exact (add_le_add h₁ h₂).trans ha

structure TableEntry (s : ShiftSpec) : Prop where
  checked : ∃ a : ℤ, Covers s 0 7000000 a ∧ endShift s a = true

lemma shift {s : ShiftSpec} (h : Fits k s) (ht : TableEntry s) (hX : 10 ≤ endpointX k)
    (he : EvenForm k) (hd : 0 < mass k) (v : Fin n → ℝ) (ho : dot (vec k) v = 0)
    (hv : dot v v = 1) (hn : s.cap = true → Tight v) :
    shifted k v (micro s.z) ≤ micro s.J := by
  obtain ⟨a,hc,hg⟩ := ht.checked
  obtain ⟨hr⟩ := h.retained
  exact checked_shift he hd hX hc hg hr ⟨unit_self hd,hv,
    by rw [unitBlock,hat_dot,ho,mul_zero],fun m hm => by
      simpa [hm] using h.pair.project m hm.ge,h.many,hn⟩

end Halfspace.Two.Test.Separated
