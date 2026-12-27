import Half.TreeShell

/-! # Soundness of the concrete tree leaf rules

Two bits per frequency select the direct product, the even shell, a
nonpositive sign, or omission. No property of the search heuristic is
used in the proof. -/
namespace Halfspace.Two.Trees
open Real Finset
noncomputable section

def loss (table : ℕ → Band) (xs : Box) (t code j : ℕ) :=
  let mode := code / 4^(j-1) % 4
  if mode = 0 then plain xs t j
  else if mode = 1 ∧ j ≤ 100 ∧ (wide xs t j → 2*j*t < 3*m) then
    P - gaussian (shellGap xs t j (table j)) (m^2)
  else if mode = 2 ∧ oddBox xs t j = true then P
  else 0

def rule (rows : ℕ → Row) (table : ℕ → Band) : Rule := ⟨rows,block,loss table⟩

theorem valid {rows : ℕ → Row} {table : ℕ → Band} (hr : ∀ i, MeshOK (rows i))
    (htab : TableOK table) : Valid (rule rows table) := by
  refine ⟨hr,fun h t _ => block_safe h t,?_⟩
  intro n a xs t ha hs hn ht hl code j
  simp only [rule,loss]
  split_ifs with hp hc ho
  · exact plain_sound ha hs hn ht hl j
  · apply loss_of_upper
    rcases le_or_gt (prodAt a j) 0 with h|h
    · exact h.trans (by positivity)
    · exact (le_abs_self _).trans ((Sel.gaussian a (z j)).trans
        (gaussian_of_le (by decide) (shell_bound ha hs hn hc.2.1 (htab j hc.2.1) hc.2.2 h)))
  · have he := odd_sound ha hs hn ho.2
    exact le_mul_of_one_le_right Ppos.le (by linarith)
  · rw [Nat.cast_zero]
    exact mul_nonneg Ppos.le (sub_nonneg.mpr (prod_le_one a j))

theorem selects {rows : ℕ → Row} {table : ℕ → Band} {fuel c : ℕ}
    (hr : ∀ i, MeshOK (rows i)) (htab : TableOK table)
    (h : verify (rule rows table) fuel [(33000,80000)] 80000 c = true)
    {n : ℕ} {a : Fin n → ℝ} (ha : dot a a = 1)
    (hb : (0.33 : ℝ)^2 ≤ ∑ i, a i ^ 4) (hu : ∀ i, |a i| ≤ 0.80) :
    Selects upperContacts a := verify_selects (valid hr htab) h ha hb hu

theorem selects_high {rows : ℕ → Row} {table : ℕ → Band} {fuel c : ℕ}
    (hr : ∀ i, MeshOK (rows i)) (htab : TableOK table)
    (h : verifyWith false (rule rows table) fuel [(55000,80000)] 80000 c = true)
    {n : ℕ} {a : Fin n → ℝ} (ha : dot a a = 1)
    (hh : ∃ i, 0.55 ≤ |a i|) (hu : ∀ i, |a i| ≤ 0.80) :
    Selects upperContacts a := HighRoot.selects (verify_safe (valid hr htab) h) ha hh hu

end
end Halfspace.Two.Trees
