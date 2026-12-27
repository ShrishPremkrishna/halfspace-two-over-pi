import Half.TestLightInt

/-! # Short-block inverse windows

Adapt the checked projection disks of TestRegion and TestDiskInt
to a smaller pair threshold, 1.04. The other shifts are unchanged. -/
namespace Halfspace.Two.Test.Separated
open Real
noncomputable section

def Tight {n : ℕ} (v : Fin n → ℝ) := ∀ b, IsPair b → dot v b ≤ 1.04

variable {n : ℕ} {b v : Fin n → ℝ} {H V z x y t D : ℝ}

structure Data (b v : Fin n → ℝ) (H V : ℝ) (cap : Bool) : Prop where
  unit : dot b b = 1
  dir : dot v v = 1
  orth : dot b v = 0
  pair : ∀ m : Fin n → ℤ, mass m = 2 → |dot b (vec m)| ≤ H
  many : PriceCap b 4 V
  narrow : cap = true → Tight v

def projectionTest (cap : Bool) (j H V x y z D : ℝ) : Prop :=
  let A := if j = 2 then H else j*V/2
  let U := (x^2+z^2+3.14159^2*j-D)/(2*3.141593)
  DiskTest j y z A U ∨ (cap = true ∧ j = 2 ∧ y*A+z*1.04 ≤ U)

def region (cap : Bool) (H V x y z D : ℝ) : Prop :=
  D ≤ x^2+z^2 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 12 → projectionTest cap (2*i) H V x y z D

variable {cap : Bool}

lemma Data.project (h : Data b v H V cap)
    (hy : |t| ≤ y) (hz : 0 ≤ z) (m : Fin n → ℤ) {j : ℝ}
    (hm : mass m = j) (hj : j = 2 ∨ 4 ≤ j) (ht : projectionTest cap j H V x y z D) :
    dot (t • b + z • v) (vec m) ≤ (x^2+z^2+3.14159^2*j-D)/(2*3.141593) := by
  let A := if j = 2 then H else j*V/2
  have ha : |dot b (vec m)| ≤ A := by
    rcases hj with rfl|hj
    · simpa [A] using h.pair m hm
    · simpa [hm,A,show j ≠ 2 by linarith] using h.many.project m (hj.trans hm.ge)
  have hd := projection_disk h.unit h.dir h.orth (vec m)
  rw [← show mass m = dot (vec m) (vec m) from rfl,hm] at hd
  rw [dot_add_left,dot_smul_left,dot_smul_left]
  have ht' : t*dot b (vec m) ≤ y*|dot b (vec m)| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _))
  refine (add_le_add_left ht' _).trans ?_
  have hp := (abs_nonneg _).trans hy
  rcases ht with ht|⟨hc,hj,ht⟩
  · exact disk_le (by rw [sq_abs]; exact hd) hp ha ht
  · exact (add_le_add (mul_le_mul_of_nonneg_left ha hp)
      (mul_le_mul_of_nonneg_left (h.narrow hc _ (mass_two_pair (hm.trans hj))) hz)).trans ht

theorem Data.region (h : Data b v H V cap) (hx : 0 ≤ x)
    (hl : x ≤ |t|) (hy : |t| ≤ y) (hy' : y ≤ 7) (hz : 0 ≤ z) (hz' : z ≤ 3.6)
    (hr : region cap H V x y z D) (hp : 0 < phi (t • b + z • v)) :
    D ≤ distanceSq (t • b + z • v) := by
  let B := t • b + z • v
  let m := nearest B
  have he : dot B B = t^2+z^2 := squared_shift h.unit h.dir h.orth _ _
  have hlo := pow_le_pow_left₀ hx hl 2
  rw [sq_abs] at hlo
  have hb : D ≤ dot B B := by linarith only [hr.1,he,hlo]
  obtain ⟨i,hi⟩ := nearest_even B hp
  by_cases hi₀ : i = 0
  · have hm : vec m = 0 := (dot_self_eq_zero _).mp (by simpa [hi₀,mass,m,B] using hi)
    change D ≤ dot (B-π • vec m) (B-π • vec m)
    rw [hm,smul_zero,sub_zero]; exact hb
  by_cases hi' : i ≤ 12
  · have hj : (2:ℝ)*i = 2 ∨ 4 ≤ (2:ℝ)*i := by
      rcases eq_or_lt_of_le (show 1 ≤ i by omega) with h₁|h₁
      · left; norm_num [← h₁]
      · right; have : (2:ℝ) ≤ i := by exact_mod_cast h₁
        linarith
    have hu := h.project hy hz m hi hj (hr.2 i (by omega) hi')
    have hπ : π^2 ≥ (3.14159:ℝ)^2 := pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d6]) _
    have hu' : 2*π*dot B (vec m) ≤ x^2+z^2+3.14159^2*(2*i)-D := by
      have hu₀ := (le_div_iff₀ (by norm_num : (0:ℝ)<2*3.141593)).mp hu
      change dot B (vec m) * _ ≤ _ at hu₀
      rcases le_total 0 (dot B (vec m)) with h₀|h₀
      · linarith only [hu₀,mul_le_mul_of_nonneg_right pi_lt_d6.le h₀]
      · linarith only [hr.1,mul_nonpos_of_nonneg_of_nonpos pi_pos.le h₀,Nat.cast_nonneg (α := ℝ) i]
    change D ≤ dot (B-π • vec m) (B-π • vec m)
    rw [dot_sub_self,dot_smul_right,dot_smul_left,dot_smul_right,he,
      ← show mass m = dot (vec m) (vec m) from rfl,show mass m = _ from hi]
    linarith only [hu',hlo,mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg i)]
  refine hb.trans (far B ?_)
  rw [he,hi]
  have h₁ : (13:ℝ) ≤ i := by exact_mod_cast (show 13 ≤ i by omega)
  have h₂ : |t|^2 ≤ (7:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) (hy.trans hy') 2
  rw [sq_abs] at h₂
  have h₃ : (3.14:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d4]) _
  linarith only [h₂,pow_le_pow_left₀ hz hz' 2,mul_le_mul_of_nonneg_right h₃
    (Nat.cast_nonneg i),h₁]

end
def WindowTest (cap : Bool) (H V W x y z D : ℝ) : Prop :=
  D ≤ (max 0 (x*W-z))^2 ∨ region cap H V x y z D


def projGuard (cap : Bool) (i : ℕ) (H V x y z D : ℤ) : Bool :=
  let j := 2*(i:ℤ)
  let a := if i = 1 then H else (i:ℤ)*V
  let u := x^2+z^2+3141590^2*j-D
  diskGuard j y z a u || (cap && decide (i = 1 ∧
    6283186*(y*a+z*1040000) ≤ 1000000*u))

lemma proj_valid {cap : Bool} {i : ℕ} {H V x y z D : ℤ}
    (h : projGuard cap i H V x y z D = true) :
    projectionTest cap (2*(i:ℝ)) (micro H) (micro V) (micro x) (micro y) (micro z) (pico D) := by
  let j := 2*(i:ℤ)
  let a := if i = 1 then H else (i:ℤ)*V
  let u := x^2+z^2+3141590^2*j-D
  have ha : (if 2*(i:ℝ) = 2 then micro H else 2*i*micro V/2) = micro a := by
    by_cases hi : i = 1
    · norm_num [a,hi]
    have hn : 2*(i:ℝ) ≠ 2 := by
      have hne : (i:ℝ) ≠ 1 := by exact_mod_cast hi
      exact fun he => hne (by linarith)
    rw [ite_eq_right hn]
    simp only [a,ite_eq_right hi,micro,Int.cast_mul,Int.cast_natCast]
    ring
  have hu : (micro x^2+micro z^2+3.14159^2*(2*i)-pico D)/(2*3.141593) =
      (u:ℝ)/6283186000000 := by
    unfold u j micro pico
    push_cast
    ring
  unfold projectionTest
  dsimp only
  rw [ha,hu]
  rcases Bool.or_eq_true_iff.mp h with hg|hg
  · left
    have he := disk_valid (j := j) (a := a) (u := u) hg
    simpa [j] using he
  obtain ⟨hc,hg⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hi,hq⟩ := of_decide_eq_true hg
  have he : 6283186*((y:ℝ)*a+z*1040000) ≤ 1000000*(u:ℝ) := by exact_mod_cast hq
  right
  refine ⟨hc,by norm_num [hi],?_⟩
  unfold micro
  linarith only [he]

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

end Halfspace.Two.Test.Separated
