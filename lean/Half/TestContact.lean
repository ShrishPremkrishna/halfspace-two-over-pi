import Half.TestQuick

/-! # From the contact table to the direct checker -/
namespace Halfspace.Two.Test
open Finset
variable {n : ℕ} {k : Fin n → ℤ}

def rowGroups (r : ContactRow) : Groups :=
  [(1,r.n1),(2,r.n2),(3,r.n3),(4,r.n4),(5,r.n5)].filter fun p => p.2 != 0

lemma expand_filter (g : Groups) : expand (g.filter fun p => p.2 != 0) = expand g := by
  induction g with
  | nil => rfl
  | cons p g ih =>
    unfold expand at ih ⊢
    by_cases hp : p.2 = 0 <;> simp [hp,ih]

lemma count_active (w : Fin n → ℕ) (j : ℕ) :
    ((active w).val.map w).count j =
      if j = 0 then 0 else (univ.filter fun i => w i = j).card := by
  rw [Multiset.count_map, ← filter_val, active, filter_filter]
  by_cases hj : j = 0
  · simp [hj, eq_comm (a := 0)]
  rw [ite_eq_right hj]
  change (univ.filter _).card = _
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  grind

lemma matches_row {r : ContactRow} (h : Two.Matches k r) :
    Matches (fun i => (k i).natAbs) (rowGroups r) := by
  obtain ⟨hmax,h₁,h₂,h₃,h₄,h₅⟩ := h
  unfold Matches rowGroups
  rw [expand_filter]
  ext j
  rw [count_active]
  by_cases hj : j ≤ 5
  · unfold multiplicity at *
    interval_cases j <;> simp [expand, List.count_replicate, *]
  · have he : (univ.filter fun i => (k i).natAbs = j) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact (lt_of_le_of_lt (hmax i) (lt_of_not_ge hj)).ne
    have h₀ : j ≠ 0 := by omega
    have h₁' : j ≠ 1 := by omega
    have h₂' : j ≠ 2 := by omega
    have h₃' : j ≠ 3 := by omega
    have h₄' : j ≠ 4 := by omega
    have h₅' : j ≠ 5 := by omega
    simp [expand, he, h₀, h₁', h₂', h₃', h₄', h₅']

def checkContact (r : ContactRow) (p : Plan) (a : Overrides) :=
  decide ((r.milli : ℤ) * p.scale ≤ 1000 * p.rad ∧ 0 < p.scale) &&
    fastReplay ⟨rowGroups r,p,a⟩

theorem stable_contact {r : ContactRow} {p : Plan} {a : Overrides}
    (h : Two.Matches k r) (hc : checkContact r p a = true) :
    Stable k ((r.milli : ℝ) / 1000) := by
  obtain ⟨he,hf⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hs⟩ := of_decide_eq_true he
  have hb := stable_of_fast (batch := [⟨rowGroups r,p,a⟩])
    (by simp [hf]) (c := ⟨rowGroups r,p,a⟩) (by simp) (matches_row h)
  apply hb.mono (by positivity)
  change _ ≤ (p.rad : ℝ) / p.scale
  rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_comm _ (1000:ℝ)]
  exact_mod_cast hr

end Halfspace.Two.Test
