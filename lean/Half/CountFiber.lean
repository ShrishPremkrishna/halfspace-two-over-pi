import Half.CountTransfer

/-! # Recover the two signs on each triple from its heavy walk

Within a fiber of the heavy sum, independent permutations of the
two groups give the uniform conditional law. -/
namespace Halfspace.Two.Count
open G Y.Matching
noncomputable section
variable {h m q k l t : ℕ}

def fiber (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ)
    (x : Cube h) (y : Cube m) :=
  avg fun σ => avg fun τ => shifted b (lin v (shuffle σ x) + lin u (shuffle τ y))

lemma exists_fiber (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) :
    ∃ f : ℝ → ℝ, onTie h m f = tieAbs v u b ∧
      ∀ x y, value x y = 0 → f (total x) = fiber v u b x y := by
  classical
  have select (s : ℝ) : ∃ z : ℝ, ∀ x y, value x y = 0 → total x = s →
      z = fiber v u b x y := by
    by_cases he : ∃ x : Cube h, ∃ y : Cube m, value x y = 0 ∧ total x = s
    · obtain ⟨x,y,hxy,rfl⟩ := he
      refine ⟨fiber v u b x y,?_⟩
      intro x' y' hx' ht
      have hl : total y = total y' := by unfold value at hxy hx'; linarith
      rw [fiber,fiber,same_avg ht.symm (fun w =>
        avg fun τ => shifted b (lin v w + lin u (shuffle τ y)))]
      exact avg_congr fun σ => same_avg hl (fun w =>
        shifted b (lin v (shuffle σ x')+lin u w))
    exact ⟨0,fun x y h₁ h₂ => (he ⟨x,y,h₁,h₂⟩).elim⟩
  choose f hf using select
  refine ⟨f,?_,fun x y hx => hf _ x y hx rfl⟩
  rw [tieAbs,← ex_shuffle₂]
  apply Ex_congr
  intro x
  apply Ex_congr
  intro y
  have he (σ : Perm h) (τ : Perm m) : value (shuffle σ x) (shuffle τ y) = value x y :=
    by simp [value,shuffled_total]
  change f (total x)*zeroAt (value x y) = _
  by_cases hv : value x y = 0
  · simp only [he,hv,zeroAt,ite_true,mul_one,hf _ x y hv rfl,fiber]
  · simp only [he,zeroAt,ite_eq_right hv,mul_zero,avg_const]

def left (x : Cube k) (z : Cube t) := triple x (neg x) z
def right (y : Cube l) (z : Cube t) := triple y (neg y) (Y.join finSumFinEquiv (neg z,neg z))

lemma left_sum (x : Cube k) (z : Cube t) : total (left x z) = total z := by
  rw [total,left,lin_triple,lin_neg]
  change total x + -total x + total z = _
  ring

lemma right_sum (y : Cube l) (z : Cube t) : total (right y z) = -2*total z := by
  rw [total,right,lin_triple,lin_neg,lin_split,lin_neg,lin_neg]
  change total y + -total y + (-total z + -total z) = _
  ring

lemma simulate (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ) (b : Fin q → ℝ)
    (f : ℝ → ℝ) (hf : ∀ x y, value x y = 0 → f (total x) = fiber v u b x y) :
    walk t f = avg fun σ => avg fun τ => Ex fun z => Ex fun x => Ex fun y =>
      shifted b (lin (v ∘ σ) (left x z) + lin (u ∘ τ) (right y z)) := by
  have hw (z : Cube t) (x : Cube k) (y : Cube l) :
      f (total z) = fiber v u b (left x z) (right y z) := by
    have ht : value (left x z) (right y z) = 0 := by
      rw [value,left_sum,right_sum]; ring
    rw [← hf _ _ ht,left_sum]
  have ht : walk t f = Ex fun z : Cube t => Ex fun x : Cube k => Ex fun y : Cube l =>
      fiber v u b (left x z) (right y z) := by
    simp only [← hw,Ex_const,walk]
  rw [ht]
  simp only [fiber,ex_avg,shuffled_lin,Function.comp_def]

end
end Halfspace.Two.Count
