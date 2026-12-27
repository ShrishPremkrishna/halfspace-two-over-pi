import Half.TestExpense

/-! # Reduced row comparison and kernel replay -/
namespace Halfspace.Two.Test
open Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {p : Plan} {f : Cubic} {a : Prices}

def rapid (g : Groups) (p : Plan) (f : Cubic) (a : Prices) (i j : ℕ) : ℤ :=
  -|triple g p f i j| * a.single i + 2 * twice g p f i j * a.pair i j +
  -|triple g p f j i| * a.single j +
  reduce2 i j (fun k => 2 * (edgeCost g p f a i j k + edgeCost g p f a j i k) +
    remainingCost g p f a i j k) g

lemma rapid_eq (hw : Matches w g) (hv : Valid w g p) (ha : SymPrices a)
    (hd : (g.map Prod.fst).Nodup) (f : Cubic) {i j : Fin n} (h : i ≠ j) :
    rapid g p f a (w i) (w j) = pairMargin g p f a (w i) (w j) := by
  have he := expense_eq hw hv ha hd f h
  have hz : remainingCost g p f a (w i) (w j) 0 = 0 := by
    unfold remainingCost
    rw [reduce3_eq hd (hw.type_mem i) (hw.type_mem j) (by simp [types]) (by simp [expense])]
    simp [rest, expense, last_zero, groupSum]
  unfold rapid pairMargin
  rw [reduce2_eq hd (hw.type_mem i) (hw.type_mem j) (by simp [edgeCost,hz]),
    rest2 hw h (by simp [edgeCost,hz]), rest2 hw h (by simp [edgeCost]),
    rest2 hw h (by simp [edgeCost]), rest2 hw h (nextCost_zero ..)]
  simp only [nextCost, edgeCost, sum_add_distrib, ← mul_sum, he, show ∀ i j, a.pair i j = a.pair j i from ha]
  ring

lemma rev_margin (hw : Matches w g) (hv : Valid w g p) (ha : SymPrices a) (f : Cubic)
    (i j : Fin n) :
    margin (a.row w) (matrix w g p f) i j = margin (a.row w) (matrix w g p f) j i := by
  have hr : a.row w i j = a.row w j i := by unfold Prices.row; grind [SymPrices]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  unfold charge
  rw [matrix_rev hw hv, hr]
  grind

def quick (g : Groups) (p : Plan) (f : Cubic) (a : Prices) : Bool :=
  guard g p && decide (g.map Prod.fst).Nodup && (types g).all fun i =>
    decide (0 < a.single i ∧ 1 ≤ loneMargin g p f a i) &&
    (types g).all fun j =>
      if j < i ∨ (i = j ∧ i ≠ 0 ∧ freq g i < 2) then true
      else decide (0 < a.pair i j ∧ 0 ≤ rapid g p f a i j)

theorem quick_rows (hw : Matches w g) (ha : SymPrices a) (hc : quick g p f a = true) :
    checkRows (a.row w) (matrix w g p f) = true := by
  obtain ⟨h₀,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hs,hd⟩ := Bool.and_eq_true_iff.mp h₀
  have hv := valid hw hs
  have hp (i j : Fin n) (h : i ≠ j) (hle : w i ≤ w j) :
      0 < a.pair (w i) (w j) ∧ 0 ≤ margin (a.row w) (matrix w g p f) i j := by
    have he := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc _ (hw.type_mem i))).2
    have ht := List.all_eq_true.mp he _ (hw.type_mem j)
    rw [ite_eq_right (not_or.mpr ⟨hle.not_gt,
      fun e => (hw.freq_two h e.1 e.2.1).not_gt e.2.2⟩)] at ht
    rw [pair_margin p f a hw h, ← rapid_eq hw hv ha (of_decide_eq_true hd) f h]
    exact of_decide_eq_true ht
  apply decide_eq_true
  intro i j
  by_cases h : i = j
  · subst j
    obtain ⟨ha',hm⟩ := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc _ (hw.type_mem i))).1
    refine ⟨by simpa [Prices.row] using ha', matrix_swap hw hv f i i, ?_⟩
    simpa only [ite_true, lone_margin p f a hw] using hm
  · have he : 0 < a.pair (w i) (w j) ∧ 0 ≤ margin (a.row w) (matrix w g p f) i j := by
      rcases le_total (w i) (w j) with h'|h'
      · exact hp i j h h'
      · rw [ha, rev_margin hw hv ha]; exact hp j i (Ne.symm h) h'
    exact ⟨by simpa [Prices.row,h] using he.1, matrix_swap hw hv f i j,
      by simpa only [ite_eq_right h] using he.2⟩

def fastReplay (c : Case) := quick c.groups c.plan (pilot c.groups c.plan) (prices c.weights)

theorem stable_of_fast {k : Fin n → ℤ} {batch : List Case} {c : Case}
    (hb : batch.all fastReplay = true) (hc : c ∈ batch)
    (hm : Matches (fun i => (k i).natAbs) c.groups) : Stable k c.plan.r := by
  have hh := List.all_eq_true.mp hb c hc
  have hv := valid hm (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1
  obtain ⟨b,he⟩ := hv.err
  exact reflect_stable (stable_of_charge hv.mass_pos hv.prob_pos hv.rad le_rfl hv.slope
    hv.height hv.drift zero_le_one (by simp) he hv.denom_pos
    (quick_rows hm (sym_prices _) hh) (identity hm hv _))

end Halfspace.Two.Test
