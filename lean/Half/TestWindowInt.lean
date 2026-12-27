import Half.TestExpInt

/-! # A checked frequency rectangle -/
namespace Halfspace.Two.Test
open Real

structure ShiftSpec where
  cap : Bool
  H : ℤ
  V : ℤ
  W : ℤ
  z : ℤ
  J : ℤ

def windowGuard (s : ShiftSpec) (x y D : ℤ) : Bool :=
  decide (x ≤ y ∧ y ≤ 7000000 ∧ 0 ≤ D) &&
   (decide (D*1000000000000 ≤ max 0 (x*s.W-1000000*s.z)^2) ||
    (decide (D ≤ x^2+s.z^2) &&
      (List.range 12).all (fun i => projGuard s.cap (i+1) s.H s.V x y s.z D)))

lemma window_valid {s : ShiftSpec} {x y D : ℤ} (h : windowGuard s x y D = true) :
    x ≤ y ∧ y ≤ 7000000 ∧ 0 ≤ D ∧
    WindowTest s.cap (micro s.H) (micro s.V) (micro s.W) (micro x) (micro y) (micro s.z)
      (pico D) := by
  simp only [windowGuard,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hx,hy,hd⟩,hh⟩ := h
  refine ⟨hx,hy,hd,?_⟩
  rcases hh with he|⟨he,hp⟩
  · left
    have hm : max 0 (micro x*micro s.W-micro s.z) =
        (max 0 (x*s.W-1000000*s.z):ℤ)/ (1000000000000:ℝ) := by
      rw [Int.cast_max,Int.cast_zero,← max_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000000),zero_div]
      unfold micro
      push_cast
      congr 1
      ring
    rw [hm]
    have hq : (D:ℝ)*1000000000000 ≤ ((max 0 (x*s.W-1000000*s.z) : ℤ):ℝ)^2 := by
      exact_mod_cast he
    unfold pico
    linarith only [hq]
  right
  constructor
  · have hq : (D:ℝ) ≤ (x:ℝ)^2 + s.z^2 := by exact_mod_cast he
    unfold pico micro
    linarith only [hq]
  intro i hi hi'
  cases i with
  | zero => omega
  | succ i => exact proj_valid (hp i (List.mem_range.mpr (by omega)))

def costUnit (x y D : ℤ) := (y-x)*upperExp D

noncomputable def atto (x : ℤ) := (x:ℝ)/1000000000000000000

structure ShiftInput {n : ℕ} (s : ShiftSpec) (b v : Fin n → ℝ) (X : ℝ) where
  data : ShiftData b v (micro s.H) (micro s.V) s.cap
  retained : Retained b (micro s.W) X
  pos : 0 < micro s.W
  lo : 0 ≤ micro s.z
  hi : micro s.z ≤ 3.6
  stop : 7 ≤ X

lemma ShiftInput.window {n : ℕ} {s : ShiftSpec} {b v : Fin n → ℝ} {X : ℝ} {x y D : ℤ}
    (h : ShiftInput s b v X) (hx : 0 ≤ x) (hc : windowGuard s x y D = true) :
    (∫ t in micro x..micro y, window b v (micro s.z) t) ≤ atto (costUnit x y D) := by
  obtain ⟨hxy,hy,hd,ht⟩ := window_valid hc
  have h₁ : micro x ≤ micro y := div_le_div_of_nonneg_right (by exact_mod_cast hxy) (by norm_num)
  have h₂ : micro y ≤ 7 := by
    have he : (y:ℝ) ≤ 7000000 := by exact_mod_cast hy
    unfold micro
    linarith
  refine (h.data.rectangle h.retained h.pos h.lo h.hi h.stop
    (by unfold micro; positivity) h₁ h₂ ht).trans ?_
  refine (mul_le_mul_of_nonneg_left (upperExp_valid hd) (sub_nonneg.mpr h₁)).trans_eq ?_
  unfold costUnit micro pico atto
  push_cast
  ring

end Halfspace.Two.Test
