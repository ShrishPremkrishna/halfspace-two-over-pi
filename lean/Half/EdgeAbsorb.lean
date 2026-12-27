import Half.EdgeLaw

/-! # A four-energy comparison after completing two squares

The two- and three-heavy cases also use this formula. No off-diagonal
pair can occur there. At size two the centered cubic is zero. -/
namespace Halfspace.Two.Sample
open G Finset Edge Halfspace.Two.Count Real
noncomputable section
variable {h m n q : ℕ}

structure Data where
  n : ℝ
  G : ℝ
  D : ℝ
  F : ℝ
  L : ℝ

def Data.disjoint (p : Data) := 12*(p.F-p.D)/Marked.four p.n
def Data.g (p : Data) := 4*p.D/pairs p.n + 2*p.disjoint
def Data.diag (p : Data) :=
  4*p.D/pairs p.n + p.disjoint - 4*p.F/(pairs p.n)^2 - p.g/p.n
def Data.mix (p : Data) :=
  4*p.L/pairs p.n + (4*p.G*p.L/(pairs p.n*(p.n-2)))^2/(4*p.g)

def heavy (h T U : ℝ) : Data := ⟨h,-2,(h-T)/2,(h^2-2*h*T+U)/4,h*T-U⟩
def light (m T U : ℝ) : Data := ⟨m,4,m/2,(m/2)^2-2*m*T+4*U,2*m*T-4*U⟩

lemma absorb (a : Fin n → ℝ) (hn : 0 < n) (ha : ∑ i, a i = 0)
    (c G D F L : ℝ) (hg : 0 < (Data.mk n G D F L).g) :
    let p := Data.mk n G D F L
    variance a c G D F L ≤ p.diag * dot a a ^ 2 + p.mix * c^2 * dot a a := by
  intro p
  have hq : 0 ≤ quart a := sum_nonneg fun _ _ => by positivity
  have hb := cubic_absorb (dot_self_nonneg a) hq hg (cubic_cs a ha hn)
    (4*G*L/(pairs n*(n-2:ℝ))*c)
  change 4*G*L/(pairs n*(n-2:ℝ))*c*cube a - p.g*quart a ≤ _ at hb
  let R := 4*G*L/(pairs n*(n-2:ℝ))
  have he : variance a c G D F L =
      (4*D/pairs n + p.disjoint - 4*F/(pairs n)^2)*dot a a^2 +
      4*L/pairs n*c^2*dot a a + (R*c*cube a-p.g*quart a) := by
    dsimp only [R,p,variance,Data.g,Data.disjoint]
    ring
  rw [he]
  apply le_trans (add_le_add le_rfl hb)
  apply le_of_eq
  dsimp only [Data.diag,Data.mix,p]
  ring

def upper (h m T U A B C F : ℝ) :=
  let W := B+A+F+T*C+mh h T B+ml m T A
  let R := C-B/pairs h-4*A/pairs m
  W^2 + R^2*(U-T^2) +
    ((heavy h T U).diag*B^2+(heavy h T U).mix*C*B) +
    ((light m T U).diag*A^2+(light m T U).mix*C*A) +
    coupled h m T U A B

def lower (h m T A B C F : ℝ) := B+A+F+T*C+mh h T B+ml m T A

theorem matrix (hh : 2 ≤ h) (hm : 2 ≤ m) (he : Even m)
    (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) {a : ℝ} (ha : 0 < a)
    (gh : 0 < (heavy h (t₁ h m) (t₂ h m)).g)
    (gl : 0 < (light m (t₁ h m) (t₂ h m)).g) :
    let T := t₁ h m
    let U := t₂ h m
    let A := dot (centered u) (centered u)
    let B := dot (centered v) (centered v)
    let C := δ v u ^ 2
    let F := dot b b
    tieMass h m * (3*a^2*lower h m T A B C F - upper h m T U A B C F) ≤
      2*a^3*(√2*tieAbs v u b) := by
  intro T U A B C F
  apply le_trans _ (integrated_bound hh hm he v u b ha)
  apply mul_le_mul_of_nonneg_left _ (tie_pos hm he).le
  apply sub_le_sub le_rfl
  apply add_le_add _ le_rfl
  apply add_le_add
  · apply add_le_add le_rfl
    exact absorb _ (by omega : 0 < h) (centered_sum (by omega) v) (δ v u)
      (-2) ((h-T)/2) ((h^2-2*h*T+U)/4) (h*T-U) gh
  · exact absorb _ (by omega : 0 < m) (centered_sum (by omega) u) (δ v u)
      4 (m/2) ((m/2)^2-2*m*T+4*U) (2*m*T-4*U) gl

end
end Halfspace.Two.Sample
