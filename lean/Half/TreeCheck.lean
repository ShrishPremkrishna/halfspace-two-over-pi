import Half.TreeFourth
import Half.TreeRoot

/-! # Kernel checker for a packed tree

Bits run from low to high. Tags 0, 1 and 2 select a contradiction,
a block or a cosine row. Tag 3 splits (7 bits for position, 17 for
coordinate, 22 for the bit length of the left subtree). A malformed
encoding can only change which tests are attempted. Depth is fuel.
Leaf strategies are parameters so they can be proved independently. -/
namespace Halfspace.Two.Trees
open Real Finset

structure Rule where
  row : ℕ → Row
  block : Box → ℕ → Bool
  loss : Box → ℕ → ℕ → ℕ → ℕ

structure Valid (r : Rule) : Prop where
  mesh : ∀ i, MeshOK (r.row i)
  contact : ∀ {xs c}, r.block xs c = true → ∀ t cut, Safe xs t cut
  bound : ∀ {n : ℕ} {a : Fin n → ℝ} {xs t}, Bad a → Fits a t 0 xs → xs.length ≤ n →
    0 < t → lowerSq xs ≤ Q^2 → ∀ code j, (r.loss xs t code j : ℝ) ≤ P * (1 - prodAt a j)

def reject (cut : Bool) (xs : Box) (t : ℕ) : Bool :=
  xs.any (fun p => decide (p.2 < p.1)) || decide (Q^2 < lowerSq xs) || (cut && heavyCut xs t)

def verifyWith (cut : Bool) (r : Rule) : ℕ → Box → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, xs, t, c =>
    if c % 4 = 0 then reject cut xs t
    else if c % 4 = 1 then r.block xs (c / 4)
    else if c % 4 = 2 then
      decide (0 < t) && decide (lowerSq xs ≤ Q^2) &&
      passes (r.row (c / 4 % 16)) (r.loss xs t (c / 64))
    else
      let i := c / 4 % 128
      let v := c / 512 % 131072
      let d := 2 ^ (c / 67108864 % 4194304)
      let rest := c / 281474976710656
      decide (i ≤ xs.length) &&
      verifyWith cut r fuel (leftBox xs i v) (min t v) (rest % d) &&
      verifyWith cut r fuel (rightBox xs t i v) t (rest / d)

abbrev verify := verifyWith true

variable {cut : Bool} {xs : Box} {t c fuel : ℕ} {r : Rule}

lemma reject_safe (h : reject cut xs t = true) : Safe xs t cut := by
  intro n a ha hm hn hs
  have hl := hs.reserve (by simpa)
  rw [total_unit ha, Nat.cast_le] at hl
  simp only [reject,hs.consistent,decide_eq_false (not_lt.mpr hl),Bool.false_or] at h
  rw [Bool.and_eq_true] at h
  exact hs.heavy ha hn (hm h.1) h.2

theorem verify_safe (hr : Valid r) (h : verifyWith cut r fuel xs t c = true) : Safe xs t cut := by
  induction fuel generalizing xs t c with
  | zero => simp [verifyWith] at h
  | succ fuel ih =>
    rw [verifyWith] at h
    split_ifs at h
    · exact reject_safe h
    · exact hr.contact h t cut
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      intro a ha _ hn hs
      have he := passes_sound (hr.mesh _) (fun jw _ =>
        hr.bound ha hs hn h.1.1 h.1.2 _ jw.1) h.2
      exact ha.small.not_ge he.le
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact join_safe _ _ h.1.1 (ih h.1.2) (ih h.2)

theorem verify_selects (hr : Valid r) (h : verify r fuel [(33000,80000)] 80000 c = true)
    {n : ℕ} {a : Fin n → ℝ} (ha : dot a a = 1)
    (hb : (0.33 : ℝ)^2 ≤ ∑ i, a i ^ 4) (hu : ∀ i, |a i| ≤ 0.80) :
    Selects upperContacts a :=
  Root.selects (verify_safe hr h) ha hb hu

lemma prod_le_one {n : ℕ} (a : Fin n → ℝ) (j : ℕ) : prodAt a j ≤ 1 := by
  apply (le_abs_self _).trans
  rw [prodAt,abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)

lemma loss_of_upper {n : ℕ} {a : Fin n → ℝ} {j u : ℕ}
    (hu : prodAt a j ≤ (u:ℝ)/P) : ((P-u:ℕ):ℝ) ≤ P * (1-prodAt a j) := by
  rcases le_total u P with h | h
  · rw [Nat.cast_sub h]
    linarith only [(le_div_iff₀ Ppos).mp hu]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg Ppos.le (sub_nonneg.mpr (prod_le_one a j))

def plain (xs : Box) (t j : ℕ) : ℕ :=
  P - if 2*j*limit xs t ≤ m then central j xs else side j t xs

lemma plain_sound {n : ℕ} {a : Fin n → ℝ} (ha : Bad a) (hs : Fits a t 0 xs)
    (hn : xs.length ≤ n) (ht : 0 < t) (hl : lowerSq xs ≤ Q^2) (j : ℕ) :
    (plain xs t j : ℝ) ≤ P * (1-prodAt a j) := by
  apply loss_of_upper
  split
  · exact hs.central_bound ha hn (by assumption) hl
  · exact hs.side_bound ha hn ht

end Halfspace.Two.Trees
