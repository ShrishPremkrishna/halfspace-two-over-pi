import Half.SelGrid

/-! # Selection from the potential boxes and the two complementary trees -/

namespace Halfspace.Two.Sel.Middle.Grid
open Real
noncomputable section

/-- Interface of Trees.HighRoot.selects. -/
def HighTree : Prop := ∀ {n : ℕ} (a : Fin n → ℝ), dot a a = 1 →
  (∃ i, 0.55 ≤ |a i|) → (∀ i, |a i| ≤ 0.80) → Selects upperContacts a

/-- Interface of Trees.Root.selects. -/
def MomentTree : Prop := ∀ {n : ℕ} (a : Fin n → ℝ), dot a a = 1 →
  (0.33 : ℝ)^2 ≤ ∑ i, a i ^ 4 → (∀ i, |a i| ≤ 0.80) → Selects upperContacts a

theorem boxes_select (checks : Checked) {n : ℕ} (a : Fin n → ℝ) (ha : dot a a = 1)
    (hl : ∃ i, 0.20 ≤ |a i|) (hu : ∀ i, |a i| ≤ 0.55)
    (hb : ∑ i, a i ^ 4 ≤ (0.33 : ℝ)^2) : Selects upperContacts a := by
  let v := fun i => |a i|
  let σ := Tuple.sortDesc v
  let u := v ∘ σ
  have h₀ (i) : 0 ≤ u i := abs_nonneg _
  have he : dot u u = 1 := by
    rw [dot_self_eq]
    change ∑ i, |a (σ i)|^2 = 1
    simp only [sq_abs]
    rw [Equiv.sum_comp σ (fun i => a i^2),← dot_self_eq,ha]
  have hf : beta u ≤ (0.33:ℝ)^2 := by
    change ∑ i, |a (σ i)|^4 ≤ (0.33:ℝ)^2
    simp only [Even.pow_abs (by decide : Even 4)]
    rwa [Equiv.sum_comp σ (fun i => a i^4)]
  obtain ⟨i,hi,hm,h₁,h₂⟩ := max_moments he h₀
  have hp : 0 < beta u := (pow_pos hi 4).trans_le h₁
  let b := √(beta u)
  have hpos : 0 < b := sqrt_pos.mpr hp
  have hβ : beta u = b^2 := (sq_sqrt hp.le).symm
  have hl' : u i^2 ≤ b := by
    apply le_of_sq_le_sq _ hpos.le
    rw [← hβ,← pow_mul]
    exact h₁
  have hn : Path.Normalized u (u i) b :=
    ⟨he,h₀,Tuple.antitone_sortDesc v,hm,⟨i,rfl⟩,hpos,hβ,hl',le_of_sq_le_sq (hβ.symm.trans_le h₂) hi.le⟩
  obtain ⟨j,hj⟩ := hl
  have hmin : 0.20 ≤ u i := by
    refine le_trans ?_ (hm (σ.symm j))
    simpa [u,v] using hj
  have hc := certified checks hn hmin (hu (σ i))
    (le_of_sq_le_sq (hβ.symm.trans_le hf) (by norm_num))
  exact selects_signs (selects_perm σ (hc.selects hn))

/-- Above .55 the high tree is necessary even under the moment cutoff. -/
theorem low_moment_selects (checks : Checked) (high : HighTree)
    {n : ℕ} (a : Fin n → ℝ) (ha : dot a a = 1)
    (hl : ∃ i, 0.20 ≤ |a i|) (hb : ∑ i, a i ^ 4 ≤ (0.33 : ℝ)^2) :
    Selects upperContacts a := by
  by_cases hh : ∃ i, 0.55 ≤ |a i|
  · apply high a ha hh
    intro i
    have he : |a i|^4 ≤ (0.33:ℝ)^2 := by
      rw [Even.pow_abs (by decide : Even 4)]
      exact (Finset.single_le_sum (f := fun j => a j ^ 4)
        (fun j _ => by positivity) (Finset.mem_univ i)).trans hb
    by_contra! h
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.80) h.le 4
    linarith only [he,h']
  exact boxes_select checks a ha hl (fun i => (lt_of_not_ge fun h => hh ⟨i,h⟩).le) hb

theorem middle (checks : Checked) (high : HighTree) (tree : MomentTree) :
    Halfspace.Two.Middle upperContacts 0.20 0.80 := by
  have mid : Halfspace.Two.Middle upperContacts 0.20 0.55 := by
    refine Path.middle_of_potentials (B := 0.33) ?_ ?_
    · intro m v h b hv hlo hhi hb _
      exact certified checks hv hlo.le hhi.le hb
    intro m v h b hv _ hhi hb
    apply tree v hv.unit
    · change (0.33:ℝ)^2 ≤ beta v
      rw [hv.moment]
      exact pow_le_pow_left₀ (by norm_num) hb.le 2
    intro i
    rw [abs_of_nonneg (hv.nonneg i)]
    exact (hv.top i).trans (hhi.le.trans (by norm_num))
  intro n a ha hl hu
  by_cases hh : ∃ i, 0.55 ≤ |a i|
  · exact high a ha hh (fun i => (hu i).le)
  exact mid a ha hl (fun i => lt_of_not_ge fun h => hh ⟨i,h⟩)

end
end Halfspace.Two.Sel.Middle.Grid
