import Half.ListSharpRows
import Half.ListBatch
import Half.ListLight
import Half.ListHybrid
import Half.ListCubic
import Half.ListScale
import Half.ListPairCheck

/-! # Linking the special certificates to the actual contact rows -/
namespace Halfspace.Two.Test

inductive ExtraCert where
  | pair (c : PairCert)
  | mix (c : MixCert)
  | custom (c : MixCert) (d : CubicData)
  | broad (c : SharpRow) (f g : {t : ShiftSpec // TableEntry t})
  | tight (c : SharpRow) (f g : {t : ShiftSpec // Separated.TableEntry t})
  | hybrid (c : Hybrid) (f g : {t : ShiftSpec // TableEntry t})
  | light (c : Finite.Cert) (f g s : {t : ShiftSpec // TableEntry t})
  | half (idx : ℕ)
  | threes
  | pending

def halfCheck (r : ContactRow) (i : ℕ) : Bool :=
  match contacts2[i]? with
  | none => false
  | some t => decide (r.n1 = 0 ∧ r.n3 = 0 ∧ r.n5 = 0 ∧
      t.n1 = r.n2 ∧ t.n2 = r.n4 ∧ t.n3 = 0 ∧ t.n4 = 0 ∧ t.n5 = 0 ∧
      r.milli ≤ 2*t.milli)

theorem half_sound {r : ContactRow} {i : ℕ} (h : RowsStable contacts2)
    (hc : halfCheck r i = true) : RowStable r := by
  cases r with
  | mk a b c d e r =>
    unfold halfCheck at hc
    split at hc
    · contradiction
    · rename_i t ht
      have hm : RowStable t := h t (List.mem_of_getElem? ht)
      cases t with
      | mk x y z u v s =>
        simp only [decide_eq_true_eq] at hc
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hle⟩ := hc
        intro n k hk
        exact halve_contact hk (t := s) hm hle

def ExtraCert.run (r : ContactRow) : ExtraCert → Bool
  | .pair c => decide (r.milli = 700) && listPairCheck (rowGroups r) c
  | .broad c f g => decide (r.milli = 700) && c.check (rowGroups r) f.val g.val 788424 615132
  | .tight c f g => decide (r.milli = 700) && c.check (rowGroups r) f.val g.val 735300 677741
  | .hybrid c f g => decide (r.milli = 700) && c.check (rowGroups r) f.val g.val
  | .custom c d => decide (r.milli = 700) && customCheck (rowGroups r) c d
  | .mix c => decide (r.milli = 700) && mixCheck (rowGroups r) c
  | .light c f g s => decide (r.milli = 700) && Finite.check (rowGroups r) c f.val g.val s.val
  | .half i => halfCheck r i
  | .threes => decide (r.n1 = 0 ∧ r.n2 = 0 ∧ r.n3 = 2 ∧ r.n4 = 0 ∧ r.n5 = 0 ∧ r.milli = 600)
  | .pending => true

def extraCheck : List ContactRow → List ExtraCert → Bool
  | [], [] => true
  | r::rs, c::cs => c.run r && extraCheck rs cs
  | _, _ => false

def extrasLeft : List ContactRow → List ExtraCert → List ContactRow
  | r::rs, .pending::cs => r :: extrasLeft rs cs
  | _::rs, _::cs => extrasLeft rs cs
  | _, _ => []

theorem extra_sound {rs : List ContactRow} {cs : List ExtraCert}
    (h₂ : RowsStable contacts2) (hc : extraCheck rs cs = true)
    (hp : RowsStable (extrasLeft rs cs)) : RowsStable rs := by
  induction rs generalizing cs with
  | nil => exact rows_nil
  | cons r rs ih =>
    cases cs with
    | nil => simp [extraCheck] at hc
    | cons c cs =>
      obtain ⟨hr,ht⟩ := Bool.and_eq_true_iff.mp hc
      cases c with
      | pair c =>
        refine rows_cons ?_ (ih ht hp)
        obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hr
        intro n k h
        rw [of_decide_eq_true hr]
        have hh := checked_pair (c := c) (matches_row h) hc
        norm_num at hh ⊢
        exact hh
      | broad c f g =>
        refine rows_cons ?_ (ih ht hp)
        obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hr
        intro n k h
        rw [of_decide_eq_true hr]
        have hh := checked_broad (h := c) (matches_row h) f.property g.property hc
        norm_num at hh ⊢
        exact hh
      | tight c f g =>
        refine rows_cons ?_ (ih ht hp)
        obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hr
        intro n k h
        rw [of_decide_eq_true hr]
        have hh := checked_tight (h := c) (matches_row h) f.property g.property hc
        norm_num at hh ⊢
        exact hh
      | hybrid c f g =>
        refine rows_cons ?_ (ih ht hp)
        obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hr
        intro n k h
        rw [of_decide_eq_true hr]
        have hh := checked_hybrid (h := c) (matches_row h) f.property g.property hc
        norm_num at hh ⊢
        exact hh
      | custom c d =>
        refine rows_cons ?_ (ih ht hp)
        obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hr
        intro n k h
        rw [of_decide_eq_true hr]
        have hh := checked_custom (p := c) (d := d) (matches_row h) hc
        norm_num at hh ⊢
        exact hh
      | mix c =>
        refine rows_cons ?_ (ih ht hp)
        obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hr
        intro n k h
        rw [of_decide_eq_true hr]
        have hh := checked_mix (p := c) (matches_row h) hc
        norm_num at hh ⊢
        exact hh
      | light c f g s =>
        refine rows_cons ?_ (ih ht hp)
        obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hr
        intro n k h
        rw [of_decide_eq_true hr]
        have hh := Finite.checked (c := c) (matches_row h) f.property g.property s.property hc
        norm_num at hh ⊢
        exact hh
      | half i => exact rows_cons (half_sound h₂ hr) (ih ht hp)
      | threes =>
        refine rows_cons ?_ (ih ht hp)
        cases r
        simp only [ExtraCert.run,decide_eq_true_eq] at hr
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hr
        intro n k h
        have hh := triple_pair h
        norm_num at hh ⊢
        exact hh
      | pending =>
        rw [extrasLeft] at hp
        exact rows_cons (hp r (by simp)) (ih ht (fun a ha => hp a (List.mem_cons_of_mem _ ha)))

def Routed (rs pending : List ContactRow) : Prop :=
  RowsStable contacts2 → RowsStable pending → RowsStable rs

theorem routed_nil : Routed [] [] := fun _ _ => rows_nil

theorem routed_cons {a b : List ContactRow} {l k : List (List ContactRow)}
    (h : Routed a b) (ht : Routed l.flatten k.flatten) :
    Routed (a::l).flatten (b::k).flatten := by
  intro h₂ hp
  apply rows_append
  · exact h h₂ (fun r hr => hp r (List.mem_append_left _ hr))
  · exact ht h₂ (fun r hr => hp r (List.mem_append_right _ hr))

theorem routed_complete {rs pending : List ContactRow} {cs : List RowCert} {es : List ExtraCert}
    (hc : batchCheck rs cs = true) (he : extraCheck (pendingRows rs cs) es = true)
    (hp : extrasLeft (pendingRows rs cs) es = pending) : Routed rs pending := by
  intro h₂ h
  rw [← hp] at h
  exact batch_sound hc (extra_sound h₂ he h)

end Halfspace.Two.Test
