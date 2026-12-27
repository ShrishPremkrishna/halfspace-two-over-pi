import Half.Directions

/-! # Common interface for block stability and selection

The normal a has unit Euclidean norm in both lemmas. Each k is a signed
integer vector on the same coordinates. In particular, zero entries of k
do not restrict the corresponding entries of a. -/
namespace Halfspace.Two

open Real Finset
noncomputable section
variable {n : ℕ}

def F (a : Fin n → ℝ) := Ex fun x => |lin a x|
def Strict (a : Fin n → ℝ) : Prop := ∀ x, lin a x ≠ 0

def vec (k : Fin n → ℤ) : Fin n → ℝ := fun i => k i
def mass (k : Fin n → ℤ) := dot (vec k) (vec k)
def ratio (k : Fin n → ℤ) := (∑ i, vec k i ^ 4) / mass k
def odds (k : Fin n → ℤ) := (univ.filter fun i => k i % 2 = 1).card
def flat (k : Fin n → ℤ) : Prop := ∀ i, |k i| ≤ 1
def special (k : Fin n → ℤ) : Prop :=
  (univ.filter fun i => |k i| = 3).card = 2 ∧
    ∀ i, |k i| = 0 ∨ |k i| = 2 ∨ |k i| = 3

/-- One finite profile in SelectUpperContacts. Multiplicities ignore signs and zeros. -/
structure ContactRow where
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  n5 : ℕ
  milli : ℕ

def multiplicity (k : Fin n → ℤ) (j : ℕ) :=
  (univ.filter fun i => (k i).natAbs = j).card

def Matches (k : Fin n → ℤ) (row : ContactRow) : Prop :=
  (∀ i, (k i).natAbs ≤ 5) ∧
  multiplicity k 1 = row.n1 ∧ multiplicity k 2 = row.n2 ∧
  multiplicity k 3 = row.n3 ∧ multiplicity k 4 = row.n4 ∧ multiplicity k 5 = row.n5

variable (rows : List ContactRow)

/-- Select §§25–27. Parity, positive mass and nonnegative radius enter in Near. -/
def Listed (k : Fin n → ℤ) (r : ℝ) : Prop :=
  (flat k ∧ r ≤ 0.714) ∨
  (162 ≤ mass k ∧ ratio k ≤ 8 ∧ r ≤ 0.7) ∨
  ∃ row ∈ rows, Matches k row ∧ r ≤ (row.milli : ℝ) / 1000

/-- A positive score reaching the closed cap for a listed block.
The cap has been squared to avoid divisions and square roots in trees. -/
structure Near (a : Fin n → ℝ) (k : Fin n → ℤ) (r : ℝ) : Prop where
  pos : 0 < mass k
  parity : (∑ i, k i) % 2 = 0
  nonneg : 0 ≤ r
  listed : Listed rows k r
  forward : 0 < dot a (vec k)
  cap : mass k ^ 2 ≤ dot a (vec k) ^ 2 * (mass k + r ^ 2)

def Contact (a : Fin n → ℝ) : Prop := ∃ k r, Near rows a k r
def Selects (a : Fin n → ℝ) : Prop := F a < √(2 / π) → Contact rows a

def Blocks : Prop := ∀ {n : ℕ} (a : Fin n → ℝ), dot a a = 1 →
  Strict a → Contact rows a → 2 / π < W a

def Small (H : ℝ) : Prop := ∀ {n : ℕ} (a : Fin n → ℝ), dot a a = 1 →
  (∀ i, |a i| ≤ H) → Selects rows a

def Large (L : ℝ) : Prop := ∀ {n : ℕ} (a : Fin n → ℝ), dot a a = 1 →
  (∃ i, L ≤ |a i|) → Selects rows a

def Middle (H L : ℝ) : Prop := ∀ {n : ℕ} (a : Fin n → ℝ), dot a a = 1 →
  (∃ i, H < |a i|) → (∀ i, |a i| < L) → Selects rows a

end
end Halfspace.Two
