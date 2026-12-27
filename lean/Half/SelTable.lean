import Half.SelContacts

/-! # Checking the part of the contact list needed for small coefficients

Only threes of multiplicity at most two can occur below mass 162.
Compare the three filtered sequences to the complete arithmetic ranges. -/

namespace Halfspace.Two.Sel

def startMass (c : ℕ) := if c = 0 then 36 else 132

def profileKeys (c : ℕ) : List (ℕ × ℕ) :=
  (List.range 81).flatMap fun j =>
    if startMass c ≤ 2*j then
      (((List.range ((2*j-9*c)/4 + 1)).reverse.filter fun b => decide (0 < b+c)).map
        fun b => (2*j - 4*b - 9*c, b))
    else []

def chosen (c : ℕ) (r : ContactRow) : Bool :=
  decide (r.n3 = c ∧ r.n4 = 0 ∧ r.n5 = 0 ∧ 700 ≤ r.milli ∧
    startMass c ≤ r.n1 + 4*r.n2 + 9*r.n3)

def rowKeys (c : ℕ) (rows : List ContactRow) : List (ℕ × ℕ) :=
  (rows.filter (chosen c)).map fun r => (r.n1,r.n2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem twos_checked : rowKeys 0 contacts2 = profileKeys 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem one_three_checked : rowKeys 1 contacts3 = profileKeys 1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem two_threes_checked : rowKeys 2 contacts3 = profileKeys 2 := by decide +kernel

lemma profileKeys_mem {j u b c : ℕ} (hj : j ≤ 80) (hl : startMass c ≤ 2*j)
    (hd : u+4*b+9*c = 2*j) (hb : 0 < b+c) : (u,b) ∈ profileKeys c := by
  refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
  rw [ite_eq_left hl]
  refine List.mem_map.mpr ⟨b, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]
    omega
  · simp only [Prod.mk.injEq, and_true]
    omega

lemma profile_row {j u b c : ℕ} (hj : j ≤ 80) (hl : startMass c ≤ 2*j)
    (hd : u+4*b+9*c = 2*j) (hb : 0 < b+c) (hc : c ≤ 2) :
    ∃ r ∈ upperContacts, r.n1 = u ∧ r.n2 = b ∧ r.n3 = c ∧ r.n4 = 0 ∧ r.n5 = 0 ∧ 700 ≤ r.milli := by
  let rows := if c = 0 then contacts2 else contacts3
  have hk : rowKeys c rows = profileKeys c := by
    unfold rows
    interval_cases c
    · exact twos_checked
    · exact one_three_checked
    · exact two_threes_checked
  have h := profileKeys_mem hj hl hd hb
  rw [← hk, rowKeys, List.mem_map] at h
  obtain ⟨r, hr, he⟩ := h
  rw [List.mem_filter, chosen, decide_eq_true_eq] at hr
  refine ⟨r, ?_, (Prod.mk.inj he).1, (Prod.mk.inj he).2, hr.2.1, hr.2.2.1,
    hr.2.2.2.1, hr.2.2.2.2.1⟩
  have hm := hr.1
  unfold rows at hm
  simp only [upperContacts, List.mem_append]
  split at hm
  · exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
  · exact Or.inl (Or.inl (Or.inr hm))

end Halfspace.Two.Sel
