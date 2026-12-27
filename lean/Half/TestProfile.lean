import Half.TestGroups
import Half.TestDrift

/-! # Exact moments for a profile, independent of padding

The base and all packed integers depend only on the active coordinates.
A marked free sign kills the character sum. Unmarked free signs factor
out of the expectation before digit extraction. -/
namespace Halfspace.Two.Test
open Finset
variable {n q : ℕ} {w : Fin n → ℕ} {g : Groups}

def numerator (g : Groups) (s : List ℕ) : ℤ :=
  if 0 ∈ s then 0 else
    tieCount (base g) (center g) (ordinary g) (changeMarks (base g) (ordinary g) s)

def corr (g : Groups) (a : ℕ) : ℤ :=
  strictCount (base g) (center g) (ordinary g) (markOne (base g) (ordinary g) a)

@[simp] lemma corr_zero (g : Groups) : corr g 0 = 0 := by
  simp [corr, strictCount, tieCount, markOne]

noncomputable section

def charList (l : List (Fin n)) (x : Cube n) := (l.map fun i => sg (x i)).prod

variable {e : Fin (size g) ⊕ Fin q ≃ Fin n}

private lemma short_total (hw : Matches w g) (ht : Test.total g = 2 * center g)
    (h0 : ∀ j, w (e (.inr j)) = 0) :
    (∑ i, w (e (.inl i))) = 2 * center g := by
  have hs := hw.total.trans ht
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hs
  simpa [h0] using hs

private lemma short_lin (h0 : ∀ j, w (e (.inr j)) = 0)
    (x : Cube (size g)) (y : Cube q) :
    lin (vec (block w)) (Y.join e (x,y)) =
      lin (vec (block (fun i => w (e (.inl i))))) x := by
  rw [Y.lin_join]
  simp [block, vec, h0, lin]

lemma Matches.prob_eq (hw : Matches w g) (ht : Test.total g = 2 * center g) :
    prob (block w) = (count g : ℝ) / 2 ^ size g := by
  obtain ⟨q,e,_,h0,hp⟩ := hw.split
  have hb := base_lt (size g)
  have he := Test.prob_eq (B := base g) (by unfold base; omega) (short_total hw ht h0)
  rw [hp] at he
  rw [← show prob (block (fun i => w (e (.inl i)))) =
    (count g : ℝ) / 2 ^ size g from he]
  unfold prob ties
  rw [Y.Ex_join e]
  simp only [short_lin h0, Ex_const]

lemma Matches.strict_eq (hw : Matches w g) (ht : Test.total g = 2 * center g) (i : Fin n) :
    strictVec (block w) i = (corr g (w i) : ℝ) / 2 ^ size g := by
  obtain ⟨q,e,_,h0,hp⟩ := hw.split
  obtain ⟨j,rfl⟩ := e.surjective i
  unfold strictVec
  rw [Y.Ex_join e]
  cases j with
  | inl j =>
    simp only [short_lin h0, Y.left_join, Ex_const]
    rw [Test.strict_eq (B := base g) (base_lt _) (short_total hw ht h0)]
    rw [show single j = flagged [j] by funext a; simp [single, flagged],
      marked_list (by simp), hp]
    rfl
  | inr j => simp [short_lin h0, Ex_mul_left, Y.Ex_coordinate, h0]

private lemma lift_marks (h0 : ∀ j, w (e (.inr j)) = 0) {l : List (Fin n)}
    (ha : 0 ∉ l.map w) : ∃ s : List (Fin (size g)), s.map (fun i => e (.inl i)) = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j =>
      obtain ⟨s,hs⟩ := ih (fun h => ha (List.mem_cons_of_mem _ h))
      exact ⟨j::s, by simp [hs]⟩
    | inr j => simp [h0] at ha

lemma Matches.moment_eq (hw : Matches w g) (ht : Test.total g = 2 * center g)
    {l : List (Fin n)} (hl : l.Nodup) :
    cond (block w) (charList l) = (numerator g (l.map w) : ℝ) / count g := by
  unfold numerator
  split
  · rename_i ha
    obtain ⟨i,hi,hi0⟩ := List.mem_map.mp ha
    have hb := base_lt n
    have hz : marked (2^(n+2)) w (flagged l) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [flagged, hi, hi0])
    rw [show charList l = chi (flagged l) by funext x; exact (chi_list hl x).symm,
      cond_eq (B := 2^(n+2)) (by omega) (hw.total.trans ht), hz]
    simp [tieCount]
  · rename_i ha
    obtain ⟨q,e,_,h0,hp⟩ := hw.split
    obtain ⟨s,rfl⟩ := lift_marks h0 ha
    have hs := List.Nodup.of_map _ hl
    let v := fun i => w (e (.inl i))
    have he : cond (block w) (charList (s.map fun i => e (.inl i))) =
        cond (block v) (chi (flagged s)) := by
      unfold cond prob ties
      rw [Y.Ex_join e, Y.Ex_join e (fun x => if lin (vec (block w)) x = 0 then 1 else 0)]
      simp only [short_lin h0, charList, List.map_map, Function.comp_def, Y.left_join,
        Ex_const, chi_list hs, v]
    have hb := base_lt (size g)
    rw [he, cond_eq (B := base g) (by unfold base; omega) (short_total hw ht h0),
      marked_list hs, hp, List.map_map]
    rfl

end

def energy (g : Groups) : ℤ := groupSum g fun a => (a : ℤ)^2
def first (g : Groups) : ℤ := groupSum g fun a => (a : ℤ) * corr g a
def diff (g : Groups) (a : ℕ) := energy g * corr g a - (a : ℤ) * first g
def errSq (g : Groups) := groupSum g fun a => diff g a ^ 2

lemma Matches.energy_eq (hw : Matches w g) :
    mass (block w) = (energy g : ℝ) := by
  rw [energy, ← hw.sum_all _ (by simp), mass, dot_self_eq]
  simp [vec, block]

lemma Matches.first_eq (hw : Matches w g) (ht : Test.total g = 2 * center g) :
    F (vec (block w)) = (first g : ℝ) / 2^size g := by
  have he : F (vec (block w)) = dot (vec (block w)) (strictVec (block w)) := by
    unfold strictVec
    rw [← Ex_mul_lin]
    simp [F, sign_mul_self']
  rw [he, first, ← hw.sum_all _ (by simp)]
  simp only [dot, vec, block, Int.cast_natCast, hw.strict_eq ht, Int.cast_sum,
    Int.cast_mul, sum_div, mul_div_assoc]

lemma Matches.err_eq (hw : Matches w g) (ht : Test.total g = 2 * center g)
    (hd : 0 < energy g) (hp : 0 < count g) :
    let c := (first g : ℝ) / (energy g * (count g : ℝ))
    let v := residual (block w) 0 c
    dot v v = (errSq g : ℝ) / (energy g * (count g : ℝ))^2 := by
  dsimp only
  rw [dot_self_eq, errSq, ← hw.sum_all _ (by simp [diff]), Int.cast_sum, sum_div]
  apply sum_congr rfl
  intro i _
  have hz : auxVec (block w) 0 i = 0 := by simp [auxVec, cond, ties]
  simp only [residual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz, sub_zero,
    hw.strict_eq ht, hw.prob_eq ht, vec, block, diff]
  push_cast
  have hd' : 0 < (energy g : ℝ) := by exact_mod_cast hd
  have hp' : 0 < (count g : ℝ) := by exact_mod_cast hp
  field_simp

end Halfspace.Two.Test
