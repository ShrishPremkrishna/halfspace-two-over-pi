import Half.FullUpper
import Half.FullReplay
import Half.Flat
import Half.TwoFinal
import Half.EventRows
import Half.ListJoin
import Half.SelListed

/-! # Lemma B for the full contact list

Induct on the integral mass of the signed block. In the only recursive
case every coefficient is even, and halving takes the fourth-moment
ratio from at most eight to at most two. The short-profile coverage
theorem therefore supplies a listed radius for the half-block. -/

namespace Halfspace.Two.Test.Full
open Finset
variable {n : ℕ} {k : Fin n → ℤ}

lemma half_tally (hq : odds k = 0) (hf : Fitting k (profile k))
    (ho : (∑ i, halfBlock k i)%2 ≠ 0) :
    tally (fun x => x/2) 1 (profile k)%2 = 1 := by
  rw [← hf.sum _ (by decide)]
  have h : (∑ i, halfBlock k i) ≡ ((∑ i, (k i).natAbs / 2 : ℕ) : ℤ) [ZMOD 2] := by
    rw [Nat.cast_sum]
    apply Int.ModEq.sum
    intro i _
    have := zero_even hq i
    change _%2 = _%2
    omega
  change _%2 = _%2 at h
  omega

/-- If the half total is odd, either the uniform drift theorem or
the finite drift check applies. -/
lemma no_tie (R : Replays) (he : (∑ i, k i)%2 = 0) (hd : 162 ≤ mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) (hb : ∃ i, 3 ≤ (k i).natAbs)
    (hq : odds k = 0) (ho : (∑ i, halfBlock k i)%2 ≠ 0) : Stable k 0.70 := by
  by_cases hu : 400 ≤ mass k
  · exact uniform_zero_odd (even_of_total k he) hu hq hr ho
  have h8 (i : Fin n) : (k i).natAbs ≤ 8 := by
    by_contra! hn
    have h₁ := weight_excess k i
    have h₂ : (9:ℝ) ≤ (k i).natAbs := by exact_mod_cast hn
    have h₃ : (81:ℝ) ≤ ((k i).natAbs:ℝ)^2 := by nlinarith only [h₂]
    nlinarith only [h₁,h₃,hr,hu]
  have hf : Fitting k (profile k) := profile_matches h8
  have hi : zoneNone.In (profile k) := by
    rw [hf.mass] at hd hu hr
    rw [hf.excess] at hr
    rw [hf.odd] at hq
    rw [hf.parity] at he
    have hd' : 162 ≤ dOf 1 (profile k) := by exact_mod_cast hd
    have hu' : dOf 1 (profile k) < 400 := by exact_mod_cast lt_of_not_ge hu
    have hr' : eOf 1 (profile k) ≤ 7*dOf 1 (profile k) := by
      have : (eOf 1 (profile k):ℝ) ≤ 7*dOf 1 (profile k) := by linarith only [hr]
      exact_mod_cast this
    constructor <;> (try simp only [zoneNone]) <;> omega
  have hz : zoneNone.Sound (fun _ => false) noSkip :=
    ⟨by decide,fun _ h => absurd h Bool.false_ne_true,fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have ht : 0 < ((profile k ++ []).drop (zoneNone.top+1)).sum := by
    rw [List.append_nil]
    exact hf.exists_over.mpr hb
  have hm : zoneNone.In (profile k ++ []) := by rwa [List.append_nil]
  rcases sweep_sound hz (a := 7) (profile_length k) hm ht with h|h
  · rw [List.append_nil] at h
    exact h k hf
  · rw [List.append_nil] at h
    exact R.none _ h (half_tally hq hf ho) k hf

/-- The smallest exceptional cap is .60, ample for the .35 half-radius. -/
lemma half_listed (he : (∑ i, k i)%2 = 0) (hp : 0 < mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 2*mass k) : Listed upperContacts k 0.35 := by
  have h : ratio k ≤ 8 := (div_le_iff₀ hp).mpr (by linarith only [hr,hp])
  suffices ∃ r : ℝ, 0.35 ≤ r ∧ Listed upperContacts k r by
    obtain ⟨r,hle,hl⟩ := this
    rcases hl with ⟨hf,hf'⟩|⟨hd,hr',hc⟩|⟨row,hm,hk,hc⟩
    · exact .inl ⟨hf,hle.trans hf'⟩
    · exact .inr (.inl ⟨hd,hr',hle.trans hc⟩)
    · exact .inr (.inr ⟨row,hm,hk,hle.trans hc⟩)
  rcases Sel.Middle.listed_or_two he hp h with hl|⟨_,_,hl⟩
  · exact ⟨_,by norm_num,hl⟩
  · refine ⟨_,?_,hl⟩
    unfold Sel.Middle.capTwo
    split_ifs <;> norm_num

theorem stable_listed (R : Replays) (T : RowsStable (contacts3 ++ contacts4 ++ contacts5))
    (k : Fin n → ℤ) (r : ℝ) (hp : 0 < mass k) (he : (∑ i, k i)%2 = 0) (hn : 0 ≤ r)
    (hl : Listed upperContacts k r) : Stable k r := by
  induction hd : massNat k using Nat.strong_induction_on generalizing k r with
  | ind d ih =>
    rcases hl with ⟨hf,hr⟩|⟨hm,hr,hc⟩|⟨row,hw,hk,hc⟩
    · exact (flat_stable k hp he hf).mono hn hr
    · by_cases hb : ∃ i, 3 ≤ (k i).natAbs
      · have hu := (div_le_iff₀ hp).mp hr
        refine Stable.mono (r := 0.70) ?_ hn (by norm_num at hc ⊢; exact hc)
        by_cases hq : odds k = 0
        · by_cases ho : (∑ i, halfBlock k i)%2 = 0
          · have hmass := half_mass hq
            have hp' : 0 < mass (halfBlock k) := by linarith only [hmass,hp]
            have hlt : massNat (halfBlock k) < d := by
              have : mass (halfBlock k) < mass k := by linarith only [hmass,hp]
              rw [mass_nat,mass_nat,hd] at this
              exact_mod_cast this
            exact stable_half hq (ih _ hlt _ _ hp' ho (by norm_num)
              (half_listed ho hp' (half_ratio hq hu)) rfl)
          · exact no_tie R he hm hu hb hq ho
        · exact upper_blocks R he hm hu hb hq
      · push Not at hb
        exact (Table.maximum_two hp he hn).2 hm (fun i => by rw [← Int.natCast_natAbs]; have := hb i; omega) hc
    · rw [upperContacts,List.append_assoc (contacts1 ++ contacts2),
        List.append_assoc (contacts1 ++ contacts2),List.mem_append] at hw
      rcases hw with hw|hw
      · exact (Table.maximum_two hp he hn).1 row hw hk hc
      · exact (T row hw k hk).mono hn hc

end Halfspace.Two.Test.Full

namespace Halfspace.Two

open Test

theorem blocks_upperContacts : Blocks upperContacts :=
  blocks_of_stable (Full.stable_listed Full.replays
    (listComplete (fun hd he hr => (Table.maximum_two hd he hr).1) eventRows))

end Halfspace.Two
