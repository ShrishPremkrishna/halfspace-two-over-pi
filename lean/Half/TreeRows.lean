import Half.SelContacts

/-! # Coverage of the .70 radius for profiles with a coordinate ≥ 3

For each triple of counts of threes, fours and fives, filter the original
rows in order, comparing the sequence of ones and twos to the arithmetic
range. No distinctness or ordering hypothesis on the input table. -/
namespace Halfspace.Two.Trees

def need (w v c : ℕ) : List (ℕ × ℕ) :=
  let d := 25*w+16*v+9*c
  let e := 600*w+240*v+72*c
  (List.range 81).flatMap fun j =>
    if d ≤ 2*j ∧ e ≤ 14*j then
      ((List.range (min ((2*j-d)/4) ((14*j-e)/12)+1)).reverse.map fun b => (2*j-d-4*b,b))
    else []

def matchRows (w v c : ℕ) (rows : List ContactRow) : List (ℕ × ℕ) :=
  (rows.filter fun r => decide (r.n5 = w ∧ r.n4 = v ∧ r.n3 = c ∧ 700 ≤ r.milli)).map
    fun r => (r.n1,r.n2)

def group (w v : ℕ) := if w = 1 then contacts5 else if v = 0 then contacts3 else contacts4

def column (w v : ℕ) : Bool :=
  (List.range ((1120 - 600*w - 240*v)/72 + 1)).all fun c =>
    if w+v+c = 0 then true else decide (matchRows w v c (group w v) = need w v c)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem col03 : column 0 0 = true := by decide +kernel
theorem col14 : column 0 1 = true := by decide +kernel
theorem col24 : column 0 2 = true := by decide +kernel
theorem col34 : column 0 3 = true := by decide +kernel
theorem col44 : column 0 4 = true := by decide +kernel
theorem col05 : column 1 0 = true := by decide +kernel
theorem col15 : column 1 1 = true := by decide +kernel
theorem col25 : column 1 2 = true := by decide +kernel

lemma all_columns {w v : ℕ} (h : 600*w+240*v ≤ 1120) : column w v = true := by
  have hw : w ≤ 1 := by omega
  interval_cases w
  · have hv : v ≤ 4 := by omega
    interval_cases v
    · exact col03
    · exact col14
    · exact col24
    · exact col34
    · exact col44
  · have hv : v ≤ 2 := by omega
    interval_cases v
    · exact col05
    · exact col15
    · exact col25

lemma large_row {w v c b u j : ℕ} (hj : j ≤ 80)
    (hd : 25*w + 16*v + 9*c + 4*b + u = 2*j)
    (he : 600*w + 240*v + 72*c + 12*b ≤ 14*j) (hp : 0 < w+v+c) :
    ∃ r ∈ upperContacts, r.n1 = u ∧ r.n2 = b ∧ r.n3 = c ∧ r.n4 = v ∧ r.n5 = w ∧
      700 ≤ r.milli := by
  have hh := all_columns (w := w) (v := v) (by omega)
  rw [column, List.all_eq_true] at hh
  have hs := hh c (List.mem_range.mpr (by omega))
  simp only [ite_eq_right hp.ne',decide_eq_true_eq] at hs
  have hm : (u,b) ∈ need w v c := by
    refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left (by constructor <;> omega)]
    refine List.mem_map.mpr ⟨b,?_,?_⟩
    · rw [List.mem_reverse,List.mem_range]; omega
    · simp only [Prod.mk.injEq,and_true]; omega
  rw [← hs, matchRows, List.mem_map] at hm
  obtain ⟨r,hr,hr'⟩ := hm
  rw [List.mem_filter,decide_eq_true_eq] at hr
  obtain ⟨hg,hw,hv,hc,hmilli⟩ := hr
  refine ⟨r,?_,(Prod.mk.inj hr').1,(Prod.mk.inj hr').2,hc,hv,hw,hmilli⟩
  simp only [upperContacts,List.mem_append]
  unfold group at hg
  split_ifs at hg <;> tauto

end Halfspace.Two.Trees
