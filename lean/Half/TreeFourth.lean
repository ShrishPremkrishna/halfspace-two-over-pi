import Half.TreeBox

/-! # A greedy upper bound for the fourth moment

After reserving the remaining lower endpoints, fill squared coordinates
from the left. The deficit between greedy and true prefix energies is
nonnegative. Charge it at the sum of the two last squared coordinates,
which is nonincreasing. All energies below are in coordinate grid units. -/
namespace Halfspace.Two.Trees
open Real Finset
open Halfspace.G (entry)
noncomputable section

def fill (y b : ℕ) (xs : Box) := min (y^2) (b - lowerSq xs)

def greedy (t : ℕ) : Box → ℕ → ℕ
  | [], b => t^2 * b
  | (_,y)::xs, b => let u := fill y b xs; u^2 + greedy t xs (b-u)

def ordered : Box → ℕ → ℕ → Bool
  | [], _, _ => true
  | (_,y)::xs, b, last =>
    let u := fill y b xs
    decide (u ≤ last) && ordered xs (b-u) u

def heavyCut (xs : Box) (t : ℕ) :=
  ordered xs (Q^2) (Q^2) && decide (greedy t xs (Q^2) < 33000^2 * Q^2)

variable {n o t b last : ℕ} {a : Fin n → ℝ} {xs : Box}
def square (a : Fin n → ℝ) (i : ℕ) := (entry a i * Q)^2
def total (a : Fin n → ℝ) (o : ℕ) := ∑ i ∈ Ico o n, square a i
def fourth (a : Fin n → ℝ) (o : ℕ) := ∑ i ∈ Ico o n, square a i ^ 2

lemma square_anti (ha : Bad a) : Antitone (square a) :=
  fun _ j h => pow_le_pow_left₀ (mul_nonneg (entry_nn ha j) Qpos.le)
    (mul_le_mul_of_nonneg_right (entry_anti ha h) Qpos.le) 2

lemma square_le (ha : Bad a) {i y : ℕ} (h : entry a i ≤ coord y) :
    square a i ≤ (y:ℝ)^2 :=
  pow_le_pow_left₀ (mul_nonneg (entry_nn ha _) Qpos.le) ((le_div_iff₀ Qpos).mp h) _

lemma Fits.reserve (hs : Fits a t o xs) (hn : o + xs.length ≤ n) :
    (lowerSq xs:ℝ) ≤ total a o := by
  have h := (div_le_iff₀ (sq_pos_of_pos Qpos)).mp (hs.energy_lower hn)
  simpa only [total, square, mul_pow, ← sum_mul, energy] using h

lemma Fits.greedy (hs : Fits a t o xs) (ha : Bad a) (hn : o + xs.length ≤ n)
    (hl : lowerSq xs ≤ b) (hb : (b:ℝ) ≤ total a o)
    (ho : ordered xs b last = true) :
    fourth a o ≤ Trees.greedy t xs b + (square a o + last) * (total a o - b) := by
  induction xs generalizing o b last with
  | nil =>
    have hx : fourth a o ≤ min (square a o) ((t:ℝ)^2) * total a o := by
      rw [total, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' := (mem_Ico.mp hi).1
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (le_min (square_anti ha hi') (square_le ha (hs i hi')))
        (sq_nonneg _)
    rw [Trees.greedy, Nat.cast_mul,Nat.cast_pow]
    refine hx.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right (square a o) ((t:ℝ)^2)) (Nat.cast_nonneg b)
    have h₂ := mul_le_mul_of_nonneg_right
      ((min_le_left (square a o) ((t:ℝ)^2)).trans (le_add_of_nonneg_right (Nat.cast_nonneg last)))
      (sub_nonneg.mpr hb)
    linarith only [h₁,h₂]
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    rw [List.length_cons] at hn
    rw [lowerSq] at hl
    let u := fill y b xs
    have hu : u ≤ b - lowerSq xs := min_le_right _ _
    have hub : u ≤ b := by omega
    have hsum : total a o = square a o + total a (o+1) :=
      sum_eq_sum_Ico_succ_bot (by omega) _
    rw [hsum] at hb
    have hrest : ((b-u:ℕ):ℝ) ≤ total a (o+1) := by
      have hr := hs.2.2.reserve (by omega)
      by_cases hf : y^2 ≤ b - lowerSq xs
      · have hv : u = y^2 := min_eq_left hf
        rw [Nat.cast_sub hub,hv,Nat.cast_pow]
        linarith only [hb,square_le ha hs.2.1]
      · have hv : u = b - lowerSq xs := min_eq_right (by omega)
        rwa [show b-u = lowerSq xs by omega]
    change (decide (u ≤ last) && ordered xs (b-u) u) = true at ho
    rw [Bool.and_eq_true,decide_eq_true_eq] at ho
    have hi := ih hs.2.2 (by omega) (by omega : lowerSq xs ≤ b-u) hrest ho.2
    have hp := mul_le_mul_of_nonneg_right
      (add_le_add (square_anti ha (Nat.le_succ o)) (le_refl (u:ℝ))) (sub_nonneg.mpr hrest)
    have hq := mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (square a o)) (Nat.cast_le.mpr ho.1 : (u:ℝ) ≤ last))
      (sub_nonneg.mpr hb)
    rw [Nat.cast_sub hub] at hi hp
    have hf : fourth a o = square a o ^ 2 + fourth a (o+1) :=
      sum_eq_sum_Ico_succ_bot (by omega) _
    rw [hf,hsum,Trees.greedy,Nat.cast_add,Nat.cast_pow]
    change _ ≤ (u:ℝ)^2 + (Trees.greedy t xs (b-u):ℝ) + _
    linarith only [hi,hp,hq]

lemma total_unit (ha : Bad a) : total a 0 = ((Q^2:ℕ):ℝ) := by
  simp only [total,square,mul_pow,← sum_mul,Nat.cast_pow]
  rw [show (∑ i ∈ Ico 0 n, entry a i ^ 2) = 1 from energy_unit ha,one_mul]

lemma Fits.heavy (hs : Fits a t 0 xs) (ha : Bad a) (hn : xs.length ≤ n)
    (hb : (0.33 : ℝ)^2 ≤ ∑ i, a i^4) (hc : heavyCut xs t = true) : False := by
  rw [heavyCut,Bool.and_eq_true,decide_eq_true_eq] at hc
  have he := total_unit ha
  have hl := hs.reserve (by simpa)
  rw [he,Nat.cast_le] at hl
  have hh := hs.greedy ha (by simpa) hl he.ge hc.1
  rw [he,sub_self,mul_zero,add_zero] at hh
  have hx : fourth a 0 = (∑ i, a i ^ 4) * (Q:ℝ)^4 := by
    rw [fourth,← range_eq_Ico,← Fin.sum_univ_eq_sum_range]
    simp [square,entry,← pow_mul,mul_pow,← sum_mul]
  rw [hx] at hh
  have hk : (Trees.greedy t xs (Q^2):ℝ) < 33000^2 * (Q:ℝ)^2 := by exact_mod_cast hc.2
  have ht := hh.trans_lt hk
  norm_num [Q] at ht
  linarith only [hb,ht]

end
end Halfspace.Two.Trees
