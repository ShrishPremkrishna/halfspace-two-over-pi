import Half.EdgeSum
import Half.TripleSampler

/-! # The two signed matchings in a sample of t triples -/
namespace Halfspace.Two.Sample
open G Y.Matching Finset Edge
noncomputable section
variable {k l t q : ℕ}

def headBand (k t : ℕ) : Band (k+k+t) (Fin k) where
  u i := Fin.castAdd t (Fin.castAdd k i)
  v i := Fin.castAdd t (Fin.natAdd k i)
  uv := by intro i j h; have := congrArg Fin.val h; simp at this; omega
  left := by intro i j h; simpa using h
  right := by intro i j h; simpa using h

def lightBand (l t : ℕ) : Band (l+l+(t+t)) (Fin l ⊕ Fin t) where
  u := Sum.elim (headBand l (t+t)).u (fun i => Fin.natAdd (l+l) (Fin.castAdd t i))
  v := Sum.elim (headBand l (t+t)).v (fun i => Fin.natAdd (l+l) (Fin.natAdd t i))
  uv := by
    intro i j h
    have := congrArg Fin.val h
    cases i <;> cases j <;> simp [headBand] at this <;> omega
  left := by
    intro i j h
    have := congrArg Fin.val h
    cases i <;> cases j <;> simp [headBand] at this ⊢ <;> omega
  right := by
    intro i j h
    have := congrArg Fin.val h
    cases i <;> cases j <;> simp [headBand] at this ⊢ <;> omega

def H (k t : ℕ) (v : Fin (k+k+t) → ℝ) (c : ℝ) :=
  cost (headBand k t) v (fun _ => -2) (fun _ => -2*c)
def L (l t : ℕ) (u : Fin (l+l+(t+t)) → ℝ) (c : ℝ) :=
  cost (lightBand l t) u (Sum.elim (fun _ => -2) (fun _ => 2))
    (Sum.elim (fun _ => 0) (fun _ => -2*c))

def heavyRow (k t : ℕ) (v : Fin (k+k+t) → ℝ) := back (k+k) v
def lightRow (l t : ℕ) (u : Fin (l+l+(t+t)) → ℝ) :=
  front t (back (l+l) u) + back t (back (l+l) u)

lemma sum_split (v : Fin (k+t) → ℝ) :
    (∑ i, v i) = (∑ i, front k v i) + ∑ i, back k v i := by
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin k ⊕ Fin t ≃ _),Fintype.sum_sum_type]
  rfl

lemma heavy_cost (v : Fin (k+k+t) → ℝ) (hv : ∑ i, v i = 0) (c : ℝ) (σ : Perm (k+k+t)) :
    dot (contrast k (v ∘ σ)) (contrast k (v ∘ σ)) +
      dot (heavyRow k t (v ∘ σ)) (heavyRow k t (v ∘ σ)) + 2*c*(∑ i, heavyRow k t (v ∘ σ) i) =
      dot v v + H k t v c σ := by
  have hs : (∑ i, (v ∘ σ) i) = 0 := (Equiv.sum_comp σ v).trans hv
  rw [sum_split (k := k+k),sum_split (k := k)] at hs
  have hp : dot v v = dot (v ∘ σ) (v ∘ σ) := (Equiv.sum_comp σ (fun i => v i*v i)).symm
  rw [hp,dot_split (k := k+k),dot_split (k := k),contrast,dot_sub_self]
  have he : H k t v c σ = -2*dot (front k (front (k+k) (v ∘ σ))) (back k (front (k+k) (v ∘ σ))) -
      2*c*((∑ i, front k (front (k+k) (v ∘ σ)) i) + ∑ i, back k (front (k+k) (v ∘ σ)) i) := by
    simp only [H,Edge.cost,headBand,onPair,quad,front,back,Function.comp_apply,zero_mul,zero_add,
      dot,← mul_sum,sum_add_distrib]
    ring
  rw [he,heavyRow]
  linarith only [congrArg (2*c*·) hs]

lemma light_cost (u : Fin (l+l+(t+t)) → ℝ) (c : ℝ) (τ : Perm (l+l+(t+t))) :
    dot (contrast l (u ∘ τ)) (contrast l (u ∘ τ)) +
      dot (lightRow l t (u ∘ τ)) (lightRow l t (u ∘ τ)) - 2*c*(∑ i, lightRow l t (u ∘ τ) i) =
      dot u u + L l t u c τ := by
  have hp : dot u u = dot (u ∘ τ) (u ∘ τ) := (Equiv.sum_comp τ (fun i => u i*u i)).symm
  rw [hp,dot_split (k := l+l),dot_split (k := l),dot_split (k := t),contrast,dot_sub_self,
      lightRow,dot_add_self,L,Edge.cost,Fintype.sum_sum_type]
  simp only [lightBand,headBand,Sum.elim_inl,Sum.elim_inr,onPair,quad,front,back,
    Function.comp_apply,zero_mul,zero_add,add_zero,dot,Pi.add_apply,
    ← mul_sum,sum_add_distrib]
  ring

end
end Halfspace.Two.Sample
