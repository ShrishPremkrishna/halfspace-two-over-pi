import Half.FlatTools

/-! # Projection onto a centered pair and its orthogonal residual -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a c : Fin n → ℝ} {b d : Fin q → ℝ} {L A B : ℝ}

structure PairData (c : Fin n → ℝ) (d : Fin q → ℝ) (L A B : ℝ) : Prop where
  pos : 0 < L
  center : ∑ i, c i = 0
  norm : dot c c + dot d d = L^2
  bound : L^2 ≤ 2
  vals : ∀ x y, form c d x y = 0 ∨ form c d x y = 2 ∨ form c d x y = -2
  first : L*A ≤ E (fun x y => |form c d x y|)
  residual : ∀ u : Fin n → ℝ, ∀ v : Fin q → ℝ, ∑ i, u i = 0 → dot u u + dot v v = 1 →
    dot u c + dot v d = 0 →
    B ≤ E (fun x y => Real.sign (form c d x y) * form u v x y +
      |form u v x y| * (if form c d x y = 0 then 1 else 0))

lemma PairData.zero (h : PairData c d L A B) (hn : 4 ≤ n) (he : Even n) :
    ∃ x y, form c d x y = 0 := by
  by_contra! hh
  have hz (x : Slice n) (y : Cube q) : form c d x y ^ 2 = 4 := by
    rcases h.vals x y with ht | ht | ht
    · exact (hh _ _ ht).elim
    all_goals rw [ht]; norm_num
  have ht := form_second he h.center d
  rw [E_congr hz, E_const] at ht
  have h₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 < (n:ℝ)-1 := by linarith
  have h₃ : n * dot c c / (n-1) ≤ 1.5 * dot c c := by
    rw [div_le_iff₀ h₂]; nlinarith [dot_self_nonneg c]
  linarith [h.norm, h.bound, dot_self_nonneg d]

lemma group_zero {u : Fin n → ℝ} {v : Fin q → ℝ} (h : dot u u + dot v v = 0) : u = 0 ∧ v = 0 := by
  have := dot_self_nonneg u
  have := dot_self_nonneg v
  rw [← dot_self_eq_zero, ← dot_self_eq_zero]; constructor <;> linarith

lemma pair_decomp (h : PairData c d L A B) (hn : 4 ≤ n) (he : Even n)
    (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1) (hf : ∀ x y, form a b x y ≠ 0) :
    ∃ (u : Fin n → ℝ) (v : Fin q → ℝ) (α τ : ℝ),
      0 < τ ∧ (∑ i, u i = 0) ∧ dot u u + dot v v = 1 ∧ dot u c + dot v d = 0 ∧
      α*L^2 = dot a c + dot b d ∧ (α*L)^2 + τ^2 = 1 ∧
      a = α • c + τ • u ∧ b = α • d + τ • v := by
  let α := (dot a c + dot b d)/L^2
  let u := a - α • c
  let v := b - α • d
  let τ := √(dot u u + dot v v)
  have hα : α*L^2 = dot a c + dot b d := div_mul_cancel₀ _ (pow_ne_zero 2 h.pos.ne')
  have hs : ∑ i, u i = 0 := by simp [u, sum_sub_distrib, ← mul_sum, ha, h.center]
  have ho : dot u c + dot v d = 0 := by
    simp only [u, v, dot_sub_left, dot_smul_left]
    linarith [congrArg (fun x => α*x) h.norm]
  have hτ : 0 < τ := by
    apply sqrt_pos.mpr
    rcases (add_nonneg (dot_self_nonneg u) (dot_self_nonneg v)).eq_or_lt with hh | hh
    · obtain ⟨hu,hv⟩ := group_zero hh.symm
      obtain ⟨x,y,hxy⟩ := h.zero hn he
      have h₁ : a = α • c := sub_eq_zero.mp hu
      have h₂ : b = α • d := sub_eq_zero.mp hv
      exact (hf x y (by rw [h₁,h₂,form_scale,hxy,mul_zero])).elim
    exact hh
  have ht : τ^2 = dot u u + dot v v := sq_sqrt (add_nonneg (dot_self_nonneg _) (dot_self_nonneg _))
  refine ⟨τ⁻¹ • u, τ⁻¹ • v, α, τ, hτ, ?_, ?_, ?_, hα, ?_, ?_, ?_⟩
  · simp [← mul_sum, hs]
  · simp only [dot_smul_left, dot_smul_right, ← mul_add, ← ht]
    field_simp
  · rw [dot_smul_left, dot_smul_left, ← mul_add, ho,mul_zero]
  · rw [ht]
    simp only [u, v, dot_sub_self, dot_smul_left, dot_smul_right]
    linarith [congrArg (fun x => α^2*x) h.norm, congrArg (fun x => α*x) hα]
  · rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    unfold u
    abel
  · rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    unfold v
    abel

end
end Halfspace.Y
