import Half.TreeCoverage
import Half.TreeRound

/-! # Unprotected shells have bounded mass

When the tail rounds to zero or one it contributes no fourth excess.
Each rounded head is bounded by rounding its upper endpoint. -/
namespace Halfspace.Two.Trees
open Real Finset
open Halfspace.G (entry)
noncomputable section

def charge (x : ℕ) := x^2 * (x^2 - 1)
def budget (j : ℕ) : Box → ℕ
  | [] => 0
  | (_,y)::xs => charge (rounded j y) + budget j xs

def lastMass (j : ℕ) (xs : Box) := 2*((budget j xs - 1)/14)

lemma charge_mono : Monotone charge := by
  intro x y h
  unfold charge
  gcongr

lemma charge_val (x : ℕ) : (charge x:ℝ) = (x:ℝ)^4 - (x:ℝ)^2 := by
  cases x with
  | zero => norm_num [charge]
  | succ x =>
    rw [charge,Nat.cast_mul,Nat.cast_sub (by exact Nat.one_le_pow _ _ (by omega))]
    push_cast
    ring

variable {n j t o : ℕ} {xs : Box} {a : Fin n → ℝ}

def atIndex (a : Fin n → ℝ) (j i : ℕ) := (round (z j * entry a i)).natAbs

lemma rounded_max (ha : Bad a) {i y : ℕ} (hu : entry a i ≤ coord y) :
    atIndex a j i ≤ rounded j y := by
  have hb := round_upper (j := j) hu
  have hl := round_mono (mul_nonneg (z_nn j) (entry_nn ha i))
  rw [round_zero] at hl
  unfold atIndex
  omega

lemma Fits.budget_bound (hs : Fits a t o xs) (ha : Bad a) (hn : o+xs.length ≤ n)
    (ht : 2*j*t < 3*m) :
    ∑ i ∈ Ico o n, charge (atIndex a j i) ≤ budget j xs := by
  induction xs generalizing o with
  | nil =>
    rw [budget,Nat.le_zero]
    apply sum_eq_zero
    intro i hi
    have h := (rounded_max ha (hs i (mem_Ico.mp hi).1)).trans (rounded_one ht)
    interval_cases atIndex a j i <;> decide
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    rw [List.length_cons] at hn
    rw [sum_eq_sum_Ico_succ_bot (by omega : o < n),budget]
    exact Nat.add_le_add (charge_mono (rounded_max ha hs.2.1)) (ih hs.2.2 (by omega))

lemma Fits.excess_le (hs : Fits a t 0 xs) (ha : Bad a) (hn : xs.length ≤ n)
    (ht : 2*j*t < 3*m) : excess (Sel.nearest a (z j)) ≤ budget j xs := by
  have h := hs.budget_bound ha (by simpa) ht
  rw [← range_eq_Ico,← Fin.sum_univ_eq_sum_range] at h
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_sum] at hh
  simpa only [excess_eq,charge_val,atIndex,entry,dite_eq_left (Fin.isLt _),Fin.eta,
    Sel.nearest] using hh

lemma Fits.mass_le (hs : Fits a t 0 xs) (ha : Bad a) (hn : xs.length ≤ n)
    (ht : 2*j*t < 3*m) (hp : 0 < prodAt a j)
    (he : 7*mass (Sel.nearest a (z j)) < excess (Sel.nearest a (z j))) :
    mass (Sel.nearest a (z j)) ≤ lastMass j xs := by
  obtain ⟨d,hd⟩ := Sel.mass_even (Sel.positive_even (a := a) (z := z j) hp)
  have h := he.trans_le (hs.excess_le ha hn ht)
  rw [hd,← mul_assoc] at h
  norm_num at h
  have hh : 14*d < budget j xs := by exact_mod_cast h
  rw [hd]
  exact_mod_cast (show 2*d ≤ lastMass j xs by unfold lastMass; omega)

end
end Halfspace.Two.Trees
