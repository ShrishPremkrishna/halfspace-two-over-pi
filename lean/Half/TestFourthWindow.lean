import Half.TestLatticeFourth

/-! # Windows with a quartic projection correction

A window may carry a weaker squared-distance bound E for each lattice
mass j. Its projection must pay for the difference D−E with the fourth
powers of the distances.
-/
namespace Halfspace.Two.Test
open Real intervalIntegral
variable {n : ℕ} {b v : Fin n → ℝ} {s : ShiftSpec} {X : ℝ}
  {x y D E : ℤ}

def fourthGuard (s : ShiftSpec) (i : ℕ) (x y D E : ℤ) : Bool :=
  let j := 2*(i:ℤ)
  let Q := x^2+s.z^2
  projGuard s.cap i s.H s.V x y s.z E &&
    decide (E ≤ Q ∧ 6*j^3*6283186^4*1000000000000*(D-E) ≤
      (max 0 (3141590^2*j+E-Q))^4)

lemma fourth_valid {i : ℕ} (h : fourthGuard s i x y D E = true) :
    projectionTest s.cap (2*i) (micro s.H) (micro s.V) (micro x) (micro y) (micro s.z) (pico E) ∧
    pico E ≤ micro x^2+micro s.z^2 ∧
    6*(2*(i:ℝ))^3*(2*3.141593)^4*(pico D-pico E) ≤
      (max 0 (3.14159^2*(2*(i:ℝ))+pico E-(micro x^2+micro s.z^2)))^4 := by
  obtain ⟨hg,ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨he,hh⟩ := of_decide_eq_true ha
  refine ⟨proj_valid hg,?_,?_⟩
  · have hm : (E:ℝ) ≤ (x:ℝ)^2+(s.z:ℝ)^2 := by exact_mod_cast he
    unfold pico micro
    linarith only [hm]
  let A := 3141590^2*(2*(i:ℝ))+(E:ℝ)-((x:ℝ)^2+(s.z:ℝ)^2)
  have hu : 6*(2*(i:ℝ))^3*6283186^4*1000000000000*((D:ℝ)-E) ≤ (max 0 A)^4 := by
    unfold A
    exact_mod_cast hh
  have hm : 3.14159^2*(2*(i:ℝ))+pico E-(micro x^2+micro s.z^2) = A/1000000000000 := by
    unfold A pico micro
    ring
  rw [hm,show max 0 (A/1000000000000) = max 0 A / 1000000000000 by
    rw [← max_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000000),zero_div]]
  unfold pico
  linarith only [hu]

def fourthWindow (s : ShiftSpec) (x y D P M : ℤ) : Bool :=
  windowGuard s x y D ||
    (decide (x ≤ y ∧ y ≤ 7000000 ∧ 0 ≤ D ∧ D ≤ x^2+s.z^2) &&
      (List.range 12).all (fun i => fourthGuard s (i+1) x y D (if i = 0 then P else M)))

lemma ShiftInput.bonus {t : ℝ} {P M : ℤ} (hi : ShiftInput s b v X)
    (hx : 0 ≤ micro x) (hl : micro x ≤ |t|) (hy : |t| ≤ micro y) (hy' : micro y ≤ 7)
    (hd : pico D ≤ micro x^2+micro s.z^2)
    (hc : (List.range 12).all (fun i => fourthGuard s (i+1) x y D
      (if i = 0 then P else M)) = true)
    (hp : 0 < wave b v (micro s.z) t) :
    pico D ≤ fourthDistance (t • b + micro s.z • v) := by
  let B := t • b + micro s.z • v
  have he : dot B B = t^2+micro s.z^2 := squared_shift hi.data.unit hi.data.dir hi.data.orth _ _
  have hlo := pow_le_pow_left₀ hx hl 2
  rw [sq_abs] at hlo
  have hQ : micro x^2+micro s.z^2 ≤ dot B B := by linarith only [hlo,he]
  obtain ⟨i,hm⟩ := nearest_even B hp
  by_cases hi₀ : i = 0
  · have hn : vec (nearest B) = 0 := (dot_self_eq_zero _).mp (by simpa [hi₀,mass] using hm)
    refine hd.trans (hQ.trans (le_trans ?_ (distance_le_fourth B)))
    rw [distanceSq,hn,smul_zero,sub_zero]
  by_cases hi' : i ≤ 12
  · have hj : (2:ℝ)*i = 2 ∨ 4 ≤ (2:ℝ)*i := by
      rcases eq_or_lt_of_le (show 1 ≤ i by omega) with h₁|h₁
      · left; norm_num [← h₁]
      · right; have : (2:ℝ) ≤ i := by exact_mod_cast h₁
        linarith
    cases i with
    | zero => contradiction
    | succ i =>
      obtain ⟨hg,hw,hc'⟩ := fourth_valid (List.all_eq_true.mp hc i (List.mem_range.mpr (by omega)))
      exact fourth_projection (by positivity) hm hQ
        (hi.data.project hy hi.lo _ hm hj hg) hw hc'
  refine hd.trans (hQ.trans ((far B ?_).trans (distance_le_fourth B)))
  rw [he,hm]
  have h₁ : (13:ℝ) ≤ i := by exact_mod_cast (show 13 ≤ i by omega)
  have h₂ : |t|^2 ≤ (7:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) (hy.trans hy') 2
  rw [sq_abs] at h₂
  have h₃ : (3.14:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d4]) _
  linarith only [h₂,pow_le_pow_left₀ hi.lo hi.hi 2,mul_le_mul_of_nonneg_right h₃
    (Nat.cast_nonneg i),h₁]

lemma ShiftInput.fourth {P M : ℤ} (hi : ShiftInput s b v X)
    (hx : 0 ≤ x) (hc : fourthWindow s x y D P M = true) :
    x ≤ y ∧ (∫ t in micro x..micro y, Test.window b v (micro s.z) t) ≤ atto (costUnit x y D) := by
  rcases Bool.or_eq_true_iff.mp hc with hw|hw
  · exact ⟨(window_valid hw).1,hi.window hx hw⟩
  obtain ⟨hg,hr⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨hxy,hy,hd,he⟩ := of_decide_eq_true hg
  have h₀ : 0 ≤ micro x := by unfold micro; positivity
  have h₁ : micro x ≤ micro y := div_le_div_of_nonneg_right (by exact_mod_cast hxy) (by norm_num)
  have h₂ : micro y ≤ 7 := by
    unfold micro
    linarith only [show (y:ℝ) ≤ 7000000 by exact_mod_cast hy]
  have h₃ : pico D ≤ micro x^2+micro s.z^2 := by
    unfold pico micro
    linarith only [show (D:ℝ) ≤ (x:ℝ)^2+(s.z:ℝ)^2 by exact_mod_cast he]
  refine ⟨hxy,le_trans ?_ ((mul_le_mul_of_nonneg_left (upperExp_valid hd)
    (sub_nonneg.mpr h₁)).trans_eq ?_)⟩
  · rw [← smul_eq_mul,← integral_const]
    apply integral_mono_on h₁ ((continuous_window _ _ _).intervalIntegrable _ _) intervalIntegrable_const
    intro t ht
    apply window_bound (h₀.trans ht.1)
    intro u hu
    by_cases hp : 0 < wave b v (micro s.z) u
    · have h := hi.bonus h₀ (ht.1.trans hu.ge) (hu.le.trans ht.2) h₂ h₃ hr hp
      exact (le_abs_self _).trans ((fourth_distance _).trans (exp_le_exp.mpr (by linarith only [h])))
    exact (le_of_not_gt hp).trans (exp_pos _).le
  unfold costUnit micro pico atto
  push_cast
  ring

def quarticWindows (s : ShiftSpec) (stop : ℤ) : List (ℤ × ℤ × ℤ × ℤ) → ℤ → ℤ → Bool
  | [], x, a => decide (x = stop ∧ 0 ≤ a)
  | (y,D,P,M)::l, x, a =>
    fourthWindow s x y D P M && quarticWindows s stop l y (a-costUnit x y D)

lemma covers_fourth {a : ℤ} (l : List (ℤ × ℤ × ℤ × ℤ))
    (hx : 0 ≤ x) (hc : quarticWindows s y l x a = true) : Covers s x y a := by
  intro m u w T hi
  induction l generalizing x a with
  | nil =>
    obtain ⟨rfl,ha⟩ := of_decide_eq_true hc
    rw [integral_same]
    unfold atto
    positivity
  | cons p l ih =>
    obtain ⟨z,D,P,M⟩ := p
    obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hz,h₁⟩ := hi.fourth hx hw
    have h₂ := ih (hx.trans hz) hr
    have hf := continuous_window u w (micro s.z)
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable (micro x) (micro z))
      (hf.intervalIntegrable (micro z) (micro y))]
    refine (add_le_add h₁ h₂).trans_eq ?_
    unfold atto
    push_cast
    ring

end Halfspace.Two.Test
