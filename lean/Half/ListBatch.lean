import Half.ListDrift
import Half.SelContacts

/-! # Replaying contact rows in list order

Every direct or drift certificate consumes one actual row. A delegated
row is copied to an explicit list of obligations. The final theorem for
a chunk requires every such obligation, also in list order. -/
namespace Halfspace.Two.Test

def RowStable (r : ContactRow) : Prop :=
  ∀ {n : ℕ} (k : Fin n → ℤ), Two.Matches k r → Stable k ((r.milli : ℝ)/1000)

def RowsStable (rows : List ContactRow) : Prop := ∀ r ∈ rows, RowStable r

theorem rows_nil : RowsStable [] := by simp [RowsStable]

theorem rows_cons {r : ContactRow} {rs : List ContactRow} (h : RowStable r)
    (hs : RowsStable rs) : RowsStable (r::rs) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact h
  · exact hs _ hi

theorem rows_append {a b : List ContactRow} (ha : RowsStable a) (hb : RowsStable b) :
    RowsStable (a ++ b) := by
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact ha i h
  · exact hb i h

theorem rows_split (n : ℕ) {rs : List ContactRow} (h : RowsStable rs) :
    RowsStable (rs.take n) ∧ RowsStable (rs.drop n) :=
  ⟨fun r hr => h r (List.mem_of_mem_take hr), fun r hr => h r (List.mem_of_mem_drop hr)⟩

inductive RowCert where
  | direct (h y u : ℤ) (prices : Overrides)
  | drift (u : ℤ)
  | other

def RowCert.run (r : ContactRow) : RowCert → Bool
  | .direct h y u ps => checkContact r ⟨1000000000,700000000,h,y,u⟩ ps
  | .drift u => driftGuard (rowGroups r) r.milli 1000000000 u
  | .other => true

def batchCheck : List ContactRow → List RowCert → Bool
  | [], [] => true
  | r::rs, c::cs => c.run r && batchCheck rs cs
  | _, _ => false

def pendingRows : List ContactRow → List RowCert → List ContactRow
  | r::rs, .other::cs => r :: pendingRows rs cs
  | _::rs, _::cs => pendingRows rs cs
  | _, _ => []

theorem batch_sound {rs : List ContactRow} {cs : List RowCert}
    (hc : batchCheck rs cs = true) (hp : RowsStable (pendingRows rs cs)) :
    RowsStable rs := by
  induction rs generalizing cs with
  | nil => exact rows_nil
  | cons r rs ih =>
    cases cs with
    | nil => simp [batchCheck] at hc
    | cons c cs =>
      obtain ⟨hr,ht⟩ := Bool.and_eq_true_iff.mp hc
      cases c with
      | direct h y u ps =>
        exact rows_cons (fun _ hm => stable_contact (p := ⟨1000000000,700000000,h,y,u⟩)
          (a := ps) hm hr) (ih ht hp)
      | drift u =>
        exact rows_cons (fun _ hm => drift_contact (t := 1000000000) (u := u) hm hr) (ih ht hp)
      | other =>
        rw [pendingRows] at hp
        exact rows_cons (hp r (by simp)) (ih ht (fun a ha => hp a (List.mem_cons_of_mem _ ha)))

theorem chunks_cons {a : List ContactRow} {b : List (List ContactRow)}
    (ha : RowsStable a) (hb : RowsStable b.flatten) : RowsStable (a::b).flatten :=
  rows_append ha hb

theorem upper_lists {a b c : List ContactRow}
    (ha : RowsStable a) (hb : RowsStable b) (hc : RowsStable c) :
    RowsStable (a ++ b ++ c) := rows_append (rows_append ha hb) hc

end Halfspace.Two.Test
