import Half.SelCoverage

/-! # Exact coverage of nonflat profiles of ratio at most eight

With the multiplicities of 3,4,5 fixed, the list is ordered by mass
and then by the number of ones. Generate this same list arithmetically.
Checking the ordered pairs avoids a quadratic membership computation. -/

namespace Halfspace.Two.Sel.Middle

def capTwo (u b : ℕ) : ℕ :=
  if u = 4 ∧ b = 7 then 690 else
  if (b = 1 ∧ (u = 4 ∨ u = 6 ∨ u = 8)) ∨ (b = 2 ∧ (u = 6 ∨ u = 8)) ∨
     (b = 5 ∧ u = 4) then 600 else 700

def profileCap (u b c d e : ℕ) := if c+d+e = 0 then capTwo u b else 700

def groupRows (c d e : ℕ) : List ContactRow :=
  if e ≠ 0 then contacts5 else if d ≠ 0 then contacts4 else if c ≠ 0 then contacts3 else contacts2

def selected (c d e : ℕ) (r : ContactRow) : Bool :=
  r.n3 == c && r.n4 == d && r.n5 == e && profileCap r.n1 r.n2 c d e ≤ r.milli

def actual (c d e : ℕ) :=
  ((groupRows c d e).filter (selected c d e)).map fun r => (r.n1,r.n2)

def expected (c d e : ℕ) : List (ℕ × ℕ) :=
  (List.range 81).flatMap fun j =>
    if 9*c+16*d+25*e ≤ 2*j then
      let n := 2*j-(9*c+16*d+25*e)
      (((List.range (n/4+1)).reverse.filter fun b =>
        decide (0 < b+c+d+e ∧ 12*b+72*c+240*d+600*e ≤ 14*j)).map fun b => (n-4*b,b))
    else []

lemma expected_mem {u b c d e j : ℕ} (hj : j ≤ 80)
    (hm : u+4*b+9*c+16*d+25*e = 2*j)
    (hs : 0 < b+c+d+e) (hr : 12*b+72*c+240*d+600*e ≤ 14*j) :
    (u,b) ∈ expected c d e := by
  refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
  rw [ite_eq_left (show 9*c+16*d+25*e ≤ 2*j by omega)]
  refine List.mem_map.mpr ⟨b,?_,?_⟩
  · rw [List.mem_filter,List.mem_reverse,List.mem_range,decide_eq_true_eq]
    exact ⟨by omega,hs,hr⟩
  · simp only [Prod.mk.injEq,and_true]
    omega

lemma group_mem {c d e : ℕ} {r : ContactRow} (h : r ∈ groupRows c d e) :
    r ∈ upperContacts := by
  simp only [upperContacts,List.mem_append]
  unfold groupRows at h
  split at h
  · exact Or.inr h
  split at h
  · exact Or.inl (Or.inr h)
  split at h
  · exact Or.inl (Or.inl (Or.inr h))
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

lemma profile_from {u b c d e j : ℕ} (hj : j ≤ 80)
    (hm : u+4*b+9*c+16*d+25*e = 2*j)
    (hs : 0 < b+c+d+e) (hr : 12*b+72*c+240*d+600*e ≤ 14*j)
    (check : actual c d e = expected c d e) :
    ∃ r ∈ upperContacts, u = r.n1 ∧ b = r.n2 ∧ c = r.n3 ∧ d = r.n4 ∧ e = r.n5 ∧
      profileCap u b c d e ≤ r.milli := by
  have h := expected_mem hj hm hs hr
  rw [← check,actual,List.mem_map] at h
  obtain ⟨r,h,he⟩ := h
  simp only [List.mem_filter,selected,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨r,group_mem h.1,rfl,rfl,h.2.1.1.1.symm,h.2.1.1.2.symm,h.2.1.2.symm,h.2.2⟩

end Halfspace.Two.Sel.Middle
