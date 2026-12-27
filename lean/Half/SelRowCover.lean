import Half.SelMassCode

/-! # Coverage by real rows of a successful checker -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma bracket_cuts {r : ℝ} {x : ℕ} {xs : List ℕ} (hl : (x:ℝ) ≤ r)
    (hu : r < 1060) (he : 1060 ∈ x::xs) :
    ∃ l h, (l,h) ∈ (x::xs).zip xs ∧ (l:ℝ) ≤ r ∧ r < h := by
  induction xs generalizing x with
  | nil =>
    simp only [List.mem_singleton] at he
    subst x
    norm_num at hl
    linarith
  | cons y ys ih =>
    have hn : 1060 ≠ x := by intro h; subst x; norm_num at hl; linarith
    have hm := (List.mem_cons.mp he).resolve_left hn
    rcases lt_or_ge r (y:ℝ) with h|h
    · exact ⟨x,y,List.mem_cons_self,hl,h⟩
    obtain ⟨l,u,h₁,h₂,h₃⟩ := ih h hm
    exact ⟨l,u,List.mem_cons_of_mem _ h₁,h₂,h₃⟩

lemma cuts_checked :
    (radCuts.zip radCuts.tail).all (fun z =>
      decide (z.2*1000 ≤ L) &&
      (z.2*1000 ≤ 680000 || z.2*1000 == 690000 || 695000 ≤ z.2*1000)) = true := by
  decide +kernel

lemma radius_row {R : ℝ} (hl : 0 ≤ R) (hu : R < 1.06) :
    ∃ x y, (x,y) ∈ radCuts.zip radCuts.tail ∧
      ((x*1000:ℕ):ℝ)/A ≤ R ∧ R ≤ ((y*1000:ℕ):ℝ)/A ∧
      y*1000 ≤ L ∧ RowCut (y*1000) := by
  have h : 1060 ∈ 0::radCuts.tail := by decide
  obtain ⟨l,r,hr,hl₁,hr₁⟩ := bracket_cuts (r := 1000*R)
    (by simp; positivity) (by linarith) h
  have hh := List.all_eq_true.mp cuts_checked (l,r) hr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at hh
  refine ⟨l,r,hr,?_,?_,hh.1,?_⟩
  · norm_num [A]; linarith
  · norm_num [A]; linarith
  exact or_assoc.mp hh.2

variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}
  {H β : ℝ} {rows : List Row} {C : ℕ}

structure Occupies (p : Param) (a : Fin n → ℝ) (β : ℝ) (k : Fin n → ℤ) (r : Row) : Prop where
  lower : (r.l:ℝ)/A ≤ radius a k
  upper : radius a k ≤ (r.r:ℝ)/A
  start : (grid:ℝ)/A*r.start ≤ β*score a k
  stop : β*score a k < (grid:ℝ)/A*((p.last:ℝ)+1)

lemma row_exists (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hk : Active a H β k) (hn : ¬ Contact upperContacts a) (hc : Covers p rows)
    (hrows : ∀ r ∈ rows, ScalarRow p C r) :
    ∃ r ∈ rows, Occupies p a β k r := by
  obtain ⟨x,y,hm,h₁,h₂,h₃,h₄⟩ := radius_row (radius_nonneg _ _) hk.rad
  have he := hk.stop.trans_le hd.stop
  have hcut := fun t => center_ok (target := t) ha hd hk hn h₁ h₂ h₃ h₄
  obtain h|⟨r,hr,hl,hu⟩ := hc x y hm
  · exact (he.not_ge (hcut _ h)).elim
  refine ⟨r,hr,by rw [hl]; exact h₁,by rw [hu]; exact h₂,?_,?_⟩
  · have h := (hrows r hr).center
    rw [hl,hu] at h
    refine le_trans (le_of_eq ?_) (hcut _ h)
    push_cast
    ring
  · refine he.trans_eq ?_
    push_cast
    ring

/-- Choice only on active vectors. The default is never read on a path. -/
lemma rows_for_hits (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hn : ¬ Contact upperContacts a) (hc : Covers p rows)
    (hrows : ∀ r ∈ rows, ScalarRow p C r) :
    ∃ f : (Fin n → ℤ) → Row, ∀ k, Active a H β k →
      f k ∈ rows ∧ Occupies p a β k (f k) := by
  classical
  have h (k) : ∃ r : Row, Active a H β k → r ∈ rows ∧ Occupies p a β k r := by
    by_cases hk : Active a H β k
    · obtain ⟨r,hr,he⟩ := row_exists ha hd hk hn hc hrows
      exact ⟨r,fun _ => ⟨hr,he⟩⟩
    exact ⟨default,fun h => (hk h).elim⟩
  exact Classical.axiomOfChoice h

end
end Halfspace.Two.Sel.Middle
