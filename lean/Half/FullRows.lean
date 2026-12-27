import Half.FullZones
import Half.FullShifts
import Half.TestLightInt
import Half.ListPairCheck

/-! # Certificates for the rows the enumeration leaves over -/
namespace Halfspace.Two.Test.Full
open Finset Real

inductive RowProof where
  | light (o i m : ℕ) (c : LightCert)
  | direct (h y u : ℤ) (prices : Overrides)
  | pair (c : PairCert)

def lightRow (o i m : ℕ) (c : LightCert) (g : Groups) : Bool :=
  match lightSpecs[o]?,lightSpecs[i]?,lightSpecs[m]? with
  | some x,some y,some z => lightCheck g c x y z
  | _,_,_ => false

def RowProof.run (ms : List ℕ) : RowProof → Bool
  | .light o i m c => lightRow o i m c (groupsOf 1 ms)
  | .direct h y u p => fastReplay ⟨groupsOf 1 ms,⟨1000000000,700000000,h,y,u⟩,p⟩
  | .pair c => listPairCheck (groupsOf 1 ms) c

theorem RowProof.sound {ms : List ℕ} {c : RowProof} (h : c.run ms = true) : Settled ms := by
  intro n k hk
  cases c with
  | light o i m c =>
    change lightRow o i m c (groupsOf 1 ms) = true at h
    unfold lightRow at h
    split at h
    · rename_i x y z hx hy hz
      exact checked_light hk (lightSpecs_valid x (List.mem_of_getElem? hx))
        (lightSpecs_valid y (List.mem_of_getElem? hy))
        (lightSpecs_valid z (List.mem_of_getElem? hz)) h
    · exact absurd h Bool.false_ne_true
  | direct a y u p =>
    have hs := stable_of_fast (batch := [⟨groupsOf 1 ms,⟨1000000000,700000000,a,y,u⟩,p⟩])
      (c := ⟨groupsOf 1 ms,⟨1000000000,700000000,a,y,u⟩,p⟩)
      (by rw [List.all_cons,show fastReplay _ = true from h]; rfl) (by simp) hk
    have hr : Plan.r ⟨1000000000,700000000,a,y,u⟩ = 0.70 := by unfold Plan.r; norm_num
    rw [hr] at hs
    exact hs
  | pair c => exact checked_pair hk h

def allRows : List (List ℕ) → List RowProof → Bool
  | [], [] => true
  | ms::rs, c::cs => c.run ms && allRows rs cs
  | _, _ => false

def Rows (rs : List (List ℕ)) : Prop := ∀ ms ∈ rs, Settled ms

theorem rows_of {rs : List (List ℕ)} {cs : List RowProof} (h : allRows rs cs = true) :
    Rows rs := by
  induction rs generalizing cs with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons ms rs ih =>
    cases cs with
    | nil => exact absurd h Bool.false_ne_true
    | cons c cs =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact fun k hk => RowProof.sound h₁ k hk
      · exact ih h₂ x hx

theorem Rows.append {a b : List (List ℕ)} (ha : Rows a) (hb : Rows b) : Rows (a++b) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact ha x h
  · exact hb x h

theorem cleared_of {z : Zone} {test : List ℕ → Bool} {skip : ℕ → ℕ → List ℕ → ℕ} {a : ℕ}
    {rs : List (List ℕ)} (hr : Rows rs)
    (h : sweep z test skip a 0 0 0 (List.replicate (7-a) 0) = rs) : Cleared z test skip a := by
  unfold Cleared
  rw [h]
  exact hr

/-- The no-tie rows need no data: the drift bound is computed. -/
def driftRow (ms : List ℕ) : Bool :=
  let g := groupsOf 1 ms
  let d := (energy g).toNat
  let E := (errSq g).toNat*10^18
  driftGuard g 700 1000000000 (rootBy E (rootGuess E)/d+1 : ℕ)

def evenRows (rs : List (List ℕ)) : Bool :=
  rs.all fun ms => Nat.beq (tally (fun x => x/2) 1 ms%2) 0 || driftRow ms

theorem even_rows {rs : List (List ℕ)} (h : evenRows rs = true) :
    ∀ ms ∈ rs, (tally (fun x => x/2) 1 ms)%2 = 1 → Settled ms := by
  intro ms hm ho n k hk
  have h₁ := List.all_eq_true.mp h ms hm
  rw [Bool.or_eq_true] at h₁
  rcases h₁ with h₁|h₁
  · have := Nat.eq_of_beq_eq_true h₁; omega
  have hs := reflect_stable (stable_drift hk h₁)
  norm_num at hs ⊢
  exact hs

end Halfspace.Two.Test.Full
