import Half.TestIdentity

/-! # Weighted row margins without labelled coordinates

An axis can meet an already selected coordinate, or pick a new
coordinate of a known weight. In the latter case subtract the selected
positions from the group sum. This works even when their weights agree.
-/
namespace Halfspace.Two.Test
open Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups}

def rest (g : Groups) (s : List ℕ) (F : ℕ → ℤ) :=
  groupSum g F - (s.map F).sum

lemma axis (hw : Matches w g) (l : List (Fin n)) (hl : l.Nodup)
    (f : Fin n → ℤ) (F : ℕ → ℤ) (h0 : F 0 = 0)
    (he : ∀ i, i ∉ l → f i = F (w i)) :
    (∑ i, f i) = (l.map f).sum + rest g (l.map w) F := by
  have hh (u : Fin n → ℤ) : (∑ i, u i) = (l.map u).sum + ∑ i ∈ l.toFinsetᶜ, u i := by
    rw [← sum_add_sum_compl l.toFinset, Finset.sum, List.toFinset_val, hl.dedup]
    rfl
  have hr : (∑ i ∈ l.toFinsetᶜ, f i) = ∑ i ∈ l.toFinsetᶜ, F (w i) :=
    sum_congr rfl fun i hi => he i (by simpa using hi)
  rw [hh f, rest, ← hw.sum_all F h0, hh (fun i => F (w i)), hr, List.map_map]
  simp [Function.comp_def]

structure Prices where
  single : ℕ → ℕ
  pair : ℕ → ℕ → ℕ

def Prices.row (a : Prices) (w : Fin n → ℕ) : Weights n :=
  fun i j => if i = j then a.single (w i) else a.pair (w i) (w j)

variable (g : Groups) (p : Plan) (f : Cubic) (a : Prices)

def loneCost (i j : ℕ) : ℤ :=
  -|triple g p f i j| * a.pair i j

def loneRev (i j : ℕ) : ℤ :=
  -|triple g p f i j| * a.pair j i

def loneMargin (i : ℕ) : ℤ :=
  diag g p f i * a.single i +
  rest g [i] (loneCost g p f a i) + rest g [i] (loneRev g p f a i)

def edgeCost (i j k : ℕ) : ℤ :=
  -|once g p f i j k| * a.pair i k

def lastCost (i j k l : ℕ) : ℤ :=
  -|distinct g p f i j k l| * a.pair k l

def nextCost (i j k : ℕ) : ℤ :=
  -|once g p f i j k| * a.pair k i +
  -|once g p f j i k| * a.pair k j +
  rest g [i,j,k] (lastCost g p f a i j k)

def pairMargin (i j : ℕ) : ℤ :=
  -|triple g p f i j| * a.single i + twice g p f i j * a.pair i j +
    rest g [i,j] (edgeCost g p f a i j) +
    (twice g p f i j * a.pair i j + -|triple g p f j i| * a.single j +
    rest g [i,j] (edgeCost g p f a j i)) +
    rest g [i,j] (nextCost g p f a i j)

@[simp] lemma triple_zero (i : ℕ) : triple g p f i 0 = 0 := by
  simp [triple, numerator, f.V0]

@[simp] lemma once_zero (i j : ℕ) : once g p f i j 0 = 0 := by
  simp [once, numerator, f.V0, f.U0]

@[simp] lemma lastCost_zero (i j k : ℕ) : lastCost g p f a i j k 0 = 0 := by
  simp [lastCost, distinct, numerator, f.U0]

@[simp] lemma nextCost_zero (i j : ℕ) : nextCost g p f a i j 0 = 0 := by
  have h (l : ℕ) : lastCost g p f a i j 0 l = 0 := by
    have h0 (x : ℕ) : f.U x 0 l = 0 := by rw [f.swap', f.U0]
    simp [lastCost, distinct, numerator, h0, f.U0]
  simp [nextCost, rest, h, groupSum]

variable {g}

lemma lone_margin (hw : Matches w g) (i : Fin n) :
    margin (a.row w) (matrix w g p f) i i = loneMargin g p f a (w i) := by
  let F := charge (a.row w) (matrix w g p f) i i
  have h (k : Fin n) (hk : k ∉ [i]) :
      ∑ l, F k l = loneRev g p f a (w i) (w k) := by
    simp only [List.mem_singleton] at hk
    rw [← add_sum_erase _ _ (mem_univ i)]
    have he : ∑ l ∈ univ.erase i, F k l = 0 := by
      apply sum_eq_zero
      intro l hl
      have hil := (mem_erase.mp hl).1.symm
      simp [F, charge, matrix, Ne.symm hk, hil]
    rw [he]
    simp [F, charge, matrix, Ne.symm hk, Prices.row, hk, loneRev]
  have h' : (∑ l, F i l) = diag g p f (w i) * a.single (w i) +
      rest g [w i] (loneCost g p f a (w i)) := by
    rw [axis hw [i] (by simp) (F i) (loneCost g p f a (w i)) (by simp [loneCost])]
    · simp [F, charge, matrix, Prices.row]
    · intro l hl
      simp only [List.mem_singleton] at hl
      simp [F, charge, matrix, Prices.row, loneCost, Ne.symm hl]
  unfold margin
  rw [axis hw [i] (by simp) _ (loneRev g p f a (w i)) (by simp [loneRev]) h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h']
  rfl

lemma pair_margin (hw : Matches w g) {i j : Fin n} (hij : i ≠ j) :
    margin (a.row w) (matrix w g p f) i j = pairMargin g p f a (w i) (w j) := by
  let F := charge (a.row w) (matrix w g p f) i j
  have h (k : Fin n) (hk : k ∉ [i,j]) :
      ∑ l, F k l = nextCost g p f a (w i) (w j) (w k) := by
    have hki : k ≠ i := by grind
    have hkj : k ≠ j := by grind
    rw [axis hw [i,j,k] (by simp [hij,hki.symm,hkj.symm]) _ (lastCost g p f a (w i) (w j) (w k))
      (lastCost_zero ..)]
    · simp [F, charge, Prices.row, matrix, hij, hij.symm, hki, hkj, hki.symm, hkj.symm,
        nextCost, add_assoc]
    · intro l hl
      have hil : i ≠ l := by grind
      have hjl : j ≠ l := by grind
      have hkl : k ≠ l := by grind
      simp [F, charge, Prices.row, matrix, hij, hki.symm, hkj.symm, hil, hjl, hkl, lastCost]
  have h₁ : (∑ l, F i l) = -|triple g p f (w i) (w j)| * a.single (w i) +
      twice g p f (w i) (w j) * a.pair (w i) (w j) +
      rest g [w i,w j] (edgeCost g p f a (w i) (w j)) := by
    rw [axis hw [i,j] (by simp [hij]) _ (edgeCost g p f a (w i) (w j)) (by simp [edgeCost])]
    · simp [F, charge, Prices.row, matrix, hij, hij.symm]
    · intro l hl
      have hil : i ≠ l := by grind
      have hjl : j ≠ l := by grind
      simp [F, charge, Prices.row, matrix, hij, hil, hjl, edgeCost]
  have h₂ : (∑ l, F j l) = twice g p f (w i) (w j) * a.pair (w i) (w j) +
      -|triple g p f (w j) (w i)| * a.single (w j) +
      rest g [w i,w j] (edgeCost g p f a (w j) (w i)) := by
    rw [axis hw [i,j] (by simp [hij]) _ (edgeCost g p f a (w j) (w i)) (by simp [edgeCost])]
    · simp [F, charge, Prices.row, matrix, hij, hij.symm]
    · intro l hl
      have hil : i ≠ l := by grind
      have hjl : j ≠ l := by grind
      simp [F, charge, Prices.row, matrix, hij, hil, hjl, edgeCost]
  unfold margin
  rw [axis hw [i,j] (by simp [hij]) _ (nextCost g p f a (w i) (w j)) (nextCost_zero ..) h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h₁,h₂]
  rfl

end Halfspace.Two.Test
