import Half.TestDisk
import Half.TestPrice

/-! # One frequency rectangle for either shifted product

Only squared lattice lengths 2,4,...,24 require a projection check.
This includes arbitrary signed shifts, with an optional stronger bound
on the projected shift when the lattice point is a signed pair.
-/
namespace Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {b v : Fin n → ℝ} {H V z x y t D : ℝ}

structure ShiftData (b v : Fin n → ℝ) (H V : ℝ) (cap : Bool) : Prop where
  unit : dot b b = 1
  dir : dot v v = 1
  orth : dot b v = 0
  pair : ∀ m : Fin n → ℤ, mass m = 2 → |dot b (vec m)| ≤ H
  many : PriceCap b 4 V
  narrow : cap = true → Narrow v

def projectionTest (cap : Bool) (j H V x y z D : ℝ) : Prop :=
  let A := if j = 2 then H else j*V/2
  let U := (x^2+z^2+3.14159^2*j-D)/(2*3.141593)
  DiskTest j y z A U ∨ (cap = true ∧ j = 2 ∧ y*A+z*1.115 ≤ U)

def region (cap : Bool) (H V x y z D : ℝ) : Prop :=
  D ≤ x^2+z^2 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 12 → projectionTest cap (2*i) H V x y z D

lemma far (B : Fin n → ℝ) (h : 4*dot B B ≤ π^2 * mass (nearest B)) :
    dot B B ≤ distanceSq B := by
  let u := π • vec (nearest B)
  have he : dot u u = π^2 * mass (nearest B) := by
    unfold u mass
    rw [dot_smul_left,dot_smul_right]
    ring
  rw [← he] at h
  change dot B B ≤ dot (B-u) (B-u)
  rw [dot_sub_self]
  have hh' := dot_self_nonneg ((2:ℝ) • B - u)
  rw [dot_sub_self,dot_smul_left,dot_smul_right,dot_smul_left] at hh'
  linarith only [h,hh']

variable {cap : Bool}

lemma ShiftData.project (h : ShiftData b v H V cap)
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

theorem ShiftData.region (h : ShiftData b v H V cap) (hx : 0 ≤ x)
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
end Halfspace.Two.Test
