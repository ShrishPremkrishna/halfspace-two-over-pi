import Half.SelBoxSelect

/-! # Covering the feasible region by adjacent closed intervals

Read cuts in increasing order of the moment, then of the maximum, then
subdivide the moment interval within a column. Only the rightmost endpoint
in each list needs a test. The overlap at cuts is harmless. -/

namespace Halfspace.Two.Sel.Middle.Grid
noncomputable section

structure Tile where
  h : ℕ
  H : ℕ
  b : ℕ
  B : ℕ
  deriving DecidableEq

def Tile.Passed (r : Tile) : Prop := ∃ pots, check ⟨r.h,r.H,r.b,r.B,pots⟩ = true

lemma passed_of_check {d : BoxData} (hd : check d = true) :
    Tile.Passed ⟨d.hlo,d.hhi,d.blo,d.bhi⟩ := ⟨d.pots,hd⟩

def Tile.Inside (r : Tile) (h b : ℝ) :=
  r.h/1000 ≤ h ∧ h ≤ r.H/1000 ∧ r.b/1000 ≤ b ∧ b ≤ r.B/1000

lemma Tile.certified {n : ℕ} {a : Fin n → ℝ} {h b : ℝ} {r : Tile}
    (ha : Path.Normalized a h b) (hi : r.Inside h b) (hc : r.Passed) :
    Path.Certified upperContacts a b := by
  obtain ⟨pots,hp⟩ := hc
  exact check_certified (d := ⟨r.h,r.H,r.b,r.B,pots⟩) ha ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2⟩ hp

variable {α : Type}

def intervals : ℕ → List (ℕ × α) → List (ℕ × ℕ × α)
  | _, [] => []
  | l, (u,v)::xs => (l,u,v)::intervals u xs

def lastCut : ℕ → List (ℕ × α) → ℕ
  | l, [] => l
  | _, (u,_)::xs => lastCut u xs

lemma find_interval {x : ℝ} {l : ℕ} {xs : List (ℕ × α)} (hn : xs ≠ [])
    (hl : l/1000 ≤ x) (hu : x ≤ (lastCut l xs:ℝ)/1000) :
    ∃ i j v, (i,j,v) ∈ intervals l xs ∧ i/1000 ≤ x ∧ x ≤ j/1000 := by
  induction xs generalizing l with
  | nil => contradiction
  | cons head xs ih =>
    obtain ⟨u,v⟩ := head
    rw [intervals]
    rcases le_or_gt x ((u:ℝ)/1000) with h|h
    · exact ⟨l,u,v,List.mem_cons_self,hl,h⟩
    have he : xs ≠ [] := by
      rintro rfl
      exact h.not_ge hu
    obtain ⟨i,j,w,hm,h₁,h₂⟩ := ih he h.le hu
    exact ⟨i,j,w,List.mem_cons_of_mem _ hm,h₁,h₂⟩

abbrev Column := ℕ × List ℕ
abbrev Band := ℕ × List Column

def firstH (b : ℕ) := if b < 280 then 200 else b
def cuts (ys : List ℕ) := ys.map fun y => (y,())

def tiles (bands : List Band) : List Tile :=
  (intervals 40 bands).flatMap fun (b,_,cs) =>
    (intervals (firstH b) cs).flatMap fun (h,H,ys) =>
      (intervals b (cuts ys)).map fun (v,w,_) => ⟨h,H,v,w⟩

def columnOK (b B H : ℕ) (ys : List ℕ) : Bool :=
  !ys.isEmpty && min B H ≤ lastCut b (cuts ys)

def bandOK (b B : ℕ) (cs : List Column) : Bool :=
  let H := lastCut (firstH b) cs
  !cs.isEmpty && (550 ≤ H || 1000*B ≤ H^2) &&
    (intervals (firstH b) cs).all fun (_,u,ys) => columnOK b B u ys

def valid (bands : List Band) : Bool :=
  !bands.isEmpty && 330 ≤ lastCut 40 bands &&
    (intervals 40 bands).all fun (b,B,cs) => bandOK b B cs

lemma nonempty_iff {α : Type} (xs : List α) : xs.isEmpty = false ↔ xs ≠ [] := by
  cases xs <;> simp

lemma cover {bands : List Band} (hv : valid bands = true)
    {h b : ℝ} (hl : 0.20 ≤ h) (hu : h ≤ 0.55)
    (hl' : h^2 ≤ b) (hu' : b ≤ h) (hb : b ≤ 0.33) :
    ∃ r ∈ tiles bands, r.Inside h b := by
  simp only [valid,Bool.and_eq_true,Bool.not_eq_true',nonempty_iff,
    decide_eq_true_eq,List.all_eq_true] at hv
  have lift {i j : ℕ} (he : i ≤ j) : (i:ℝ)/1000 ≤ j/1000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by norm_num)
  obtain ⟨l,u,cs,hm,h₁,h₂⟩ := find_interval hv.1.1 (x := b)
    (by norm_num; nlinarith) (hb.trans (le_trans (by norm_num) (lift hv.1.2)))
  have hc := hv.2 (l,u,cs) hm
  simp only [bandOK,Bool.and_eq_true,Bool.not_eq_true',nonempty_iff,
    Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  have hh : (firstH l:ℝ)/1000 ≤ h := by
    unfold firstH
    split
    · norm_num at hl ⊢; exact hl
    exact h₁.trans hu'
  have hh' : h ≤ (lastCut (firstH l) cs:ℝ)/1000 := by
    rcases hc.1.2 with he|he
    · exact hu.trans (le_trans (by norm_num) (lift he))
    have ht : 1000*(u:ℝ) ≤ (lastCut (firstH l) cs:ℝ)^2 := by exact_mod_cast he
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [ht,h₂,hl']
  obtain ⟨i,j,ys,hm',h₃,h₄⟩ := find_interval hc.1.1 hh hh'
  have hy := hc.2 (i,j,ys) hm'
  simp only [columnOK,Bool.and_eq_true,Bool.not_eq_true',nonempty_iff,
    decide_eq_true_eq] at hy
  have hend : b ≤ (lastCut l (cuts ys):ℝ)/1000 := by
    refine le_trans ?_ (lift hy.2)
    rw [Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
    exact le_min h₂ (hu'.trans h₄)
  obtain ⟨v,w,z,hm'',h₅,h₆⟩ := find_interval (by simpa [cuts] using hy.1) h₁ hend
  exact ⟨⟨i,j,v,w⟩,List.mem_flatMap.mpr ⟨_,hm,List.mem_flatMap.mpr
    ⟨_,hm',List.mem_map.mpr ⟨_,hm'',rfl⟩⟩⟩,h₃,h₄,h₅,h₆⟩

end
end Halfspace.Two.Sel.Middle.Grid
