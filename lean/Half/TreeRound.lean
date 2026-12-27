import Half.TreeCheck
import Half.SelCells

/-! # Certifying the sign by a common rounded head -/
namespace Halfspace.Two.Trees
open Real Finset
open Halfspace.G (entry)
noncomputable section

def rounded (j x : ℕ) := (2*(j*x) + m)/(2*m)
def fixed (j : ℕ) : Box → Bool
  | [] => true
  | (x,y)::xs => decide (rounded j x = rounded j y) && fixed j xs
def sumLo (j : ℕ) : Box → ℕ
  | [] => 0
  | (x,_)::xs => rounded j x + sumLo j xs
def oddBox (xs : Box) (t j : ℕ) : Bool :=
  decide (2*j*t < m) && fixed j xs && decide (sumLo j xs % 2 = 1)

variable {n o t j : ℕ} {xs : Box} {a : Fin n → ℝ}

lemma rounded_eq (j x : ℕ) : round (z j * coord x) = (rounded j x : ℤ) := by
  rw [coord_mul,round_eq,Int.floor_eq_iff]
  have hp := mpos
  have hq : 0 < 2*m := by decide
  have hl : (rounded j x:ℝ)*(2*m) ≤ 2*(↑(j*x:ℕ):ℝ) + m := by
    exact_mod_cast Nat.div_mul_le_self (2*(j*x)+m) (2*m)
  have hu : 2*(↑(j*x:ℕ):ℝ) + m < ((rounded j x:ℝ)+1)*(2*m) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (rounded j x))
  push_cast at hl hu ⊢
  constructor <;> field_simp <;> linarith

lemma rounded_zero (h : 2*j*t < m) : rounded j t = 0 := by
  rw [mul_assoc] at h
  exact Nat.div_eq_of_lt (by omega)

lemma rounded_one (h : 2*j*t < 3*m) : rounded j t ≤ 1 := by
  rw [mul_assoc] at h
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2*m)).mpr (by omega))

lemma round_mono {x y : ℝ} (h : x ≤ y) : round x ≤ round y := by
  rw [round_eq,round_eq]
  exact Int.floor_mono (by gcongr)

lemma round_upper {y : ℕ} {u : ℝ} (hu : u ≤ coord y) :
    round (z j * u) ≤ (rounded j y:ℤ) := by
  rw [← rounded_eq]
  exact round_mono (mul_le_mul_of_nonneg_left hu (z_nn j))

lemma round_lower {x : ℕ} {u : ℝ} (hl : coord x ≤ u) :
    (rounded j x:ℤ) ≤ round (z j * u) := by
  rw [← rounded_eq]
  exact round_mono (mul_le_mul_of_nonneg_left hl (z_nn j))

lemma Fits.fixed_sum (hs : Fits a t o xs) (ha : Bad a) (hn : o+xs.length ≤ n)
    (ht : 2*j*t < m) (hf : fixed j xs = true) :
    ∑ i ∈ Ico o n, round (z j * entry a i) = (sumLo j xs:ℤ) := by
  induction xs generalizing o with
  | nil =>
    rw [sumLo,Nat.cast_zero]
    apply sum_eq_zero
    intro i hi
    have hu := round_upper (j := j) (hs i (mem_Ico.mp hi).1)
    have hl := round_mono (mul_nonneg (z_nn j) (entry_nn ha i))
    rw [rounded_zero ht,Nat.cast_zero] at hu
    rw [round_zero] at hl
    exact le_antisymm hu hl
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    rw [List.length_cons] at hn
    rw [fixed,Bool.and_eq_true,decide_eq_true_eq] at hf
    have hu := round_upper (j := j) hs.2.1
    rw [← hf.1] at hu
    rw [sum_eq_sum_Ico_succ_bot (by omega : o < n),ih hs.2.2 (by omega) hf.2,
      le_antisymm hu (round_lower hs.1),sumLo,Nat.cast_add]

lemma odd_sound (ha : Bad a) (hs : Fits a t 0 xs) (hn : xs.length ≤ n)
    (h : oddBox xs t j = true) : prodAt a j ≤ 0 := by
  by_contra! hp
  simp only [oddBox,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := Sel.positive_even (a := a) (z := z j) hp
  have hh := hs.fixed_sum ha (by simpa) h.1.1 h.1.2
  rw [← range_eq_Ico,← Fin.sum_univ_eq_sum_range] at hh
  simp only [entry,dite_eq_left (Fin.isLt _),Fin.eta] at hh
  unfold Sel.nearest at he
  rw [hh] at he
  omega

end
end Halfspace.Two.Trees
