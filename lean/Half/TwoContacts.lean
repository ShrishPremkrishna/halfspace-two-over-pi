import Half.FourLightWin
import Half.SelContacts

/-! # Which maximum-two profiles are needed by tree-free selection? -/
namespace Halfspace.Two.Table
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {row : ContactRow} {r : ℝ}

def milli (h m : ℕ) : ℕ :=
  if h=1 ∧ (m=4 ∨ m=6) then 600 else
  if h=1 ∧ m=8 then 654 else
  if h=2 ∧ m=6 then 600 else
  if h=2 ∧ m=8 then 675 else
  if h=5 ∧ m=4 then 660 else
  if h=7 ∧ m=4 then 690 else 700

def radius (h m : ℕ) : ℝ := milli h m / 1000

def valid (w : ContactRow) : Bool := decide
  (w.n3 = 0 ∧ w.n4 = 0 ∧ w.n5 = 0 ∧
    w.milli ≤ (if w.n2 = 0 then 714 else milli w.n2 w.n1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem contacts : (contacts1 ++ contacts2).all valid = true := by decide +kernel

lemma count_eq (k : Fin n → ℤ) (j : ℕ) : count k j = multiplicity k j := by
  simp only [count,multiplicity,← Int.natCast_natAbs,Int.natCast_inj,
    sum_boole,Nat.cast_id]

lemma absent {j : ℕ} (hz : multiplicity k j = 0) (i : Fin n) : (k i).natAbs ≠ j := by
  intro he
  have hf := card_eq_zero.mp hz
  have hm : i ∈ univ.filter (fun i => (k i).natAbs = j) := mem_filter.mpr ⟨mem_univ _,he⟩
  rw [hf] at hm
  exact notMem_empty _ hm

lemma at_most (h m : ℕ) : radius h m ≤ 0.7 := by
  have ht : milli h m ≤ 700 := by unfold milli; split_ifs <;> decide
  have hp : (milli h m:ℝ) ≤ 700 := by exact_mod_cast ht
  unfold radius; linarith

def Profiles : Prop :=
  ∀ h m : ℕ, 0 < h → 2 ≤ m → Even m → MixedAt h m (radius h m)

theorem finite (win : Profiles) (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0)
    (hr : 0 ≤ r) (hw : row ∈ contacts1 ++ contacts2)
    (hk : Matches k row) (hs : r ≤ (row.milli:ℝ)/1000) : Stable k r := by
  have hv := List.all_eq_true.mp contacts row hw
  rw [valid,decide_eq_true_eq] at hv
  obtain ⟨hb,h1,h2,h3,h4,h5⟩ := hk
  obtain ⟨e3,e4,e5,hr'⟩ := hv
  have hmax (i : Fin n) : |k i| ≤ 2 := by
    have := absent (h3.trans e3) i
    have := absent (h4.trans e4) i
    have := absent (h5.trans e5) i
    specialize hb i
    rw [← Int.natCast_natAbs]
    omega
  by_cases hz : row.n2 = 0
  · rw [ite_eq_left hz] at hr'
    have hf : flat k := by
      intro i
      have := absent (h2.trans hz) i
      specialize hmax i
      rw [← Int.natCast_natAbs] at hmax ⊢
      omega
    have hu : (row.milli:ℝ) ≤ 714 := by exact_mod_cast hr'
    exact (flat_stable k hd he hf).mono hr (by linarith)
  rw [ite_eq_right hz] at hr'
  have hu : (row.milli:ℝ) ≤ milli row.n2 row.n1 := by exact_mod_cast hr'
  have hle : r ≤ radius row.n2 row.n1 := by unfold radius; linarith
  apply reduce_two_at hr (hle.trans (at_most _ _)) hd he hmax
  obtain ⟨h,m,hh,hm,hev,_⟩ := split_two hmax he
  rw [hm] at hev
  rw [show count k 1 = row.n1 from (count_eq k 1).trans h1] at hev ⊢
  rw [show count k 2 = row.n2 from (count_eq k 2).trans h2]
  exact fun hh' hm' => MixedAt.mono (win _ _ hh' hm' hev) hle

theorem large (win : Profiles) (hd : 162 ≤ mass k) (he : (∑ i, k i) % 2 = 0)
    (hk : ∀ i, |k i| ≤ 2) (hr : 0 ≤ r) (hs : r ≤ 0.7) : Stable k r := by
  apply reduce_two_at hr hs (by linarith) he hk
  obtain ⟨h,m,hh,hm,hev,_,heq,_⟩ := split_two hk he
  rw [← hh,← hm]
  have hn : 162 ≤ 4*h+m := by rw [heq] at hd; exact_mod_cast hd
  have ht : milli h m = 700 := by unfold milli; split_ifs <;> omega
  intro hp hm'
  apply MixedAt.mono (win h m hp hm' hev)
  rw [radius,ht]
  norm_num
  linarith

end
end Halfspace.Two.Table

namespace Halfspace.Two.Table

theorem baseline (win : Profiles) : TwoWeights := by
  apply two_of_mixed
  intro h m hh hm he
  apply MixedAt.mono (win h m hh hm he)
  have hlo : 600 ≤ milli h m := by unfold milli; split_ifs <;> decide
  unfold twoRadius radius
  split_ifs with hs
  · have hn : 64 ≤ 4*h+m := by exact_mod_cast hs
    rw [show milli h m = 700 by unfold milli; split_ifs <;> omega]
    norm_num
  · have hp : (600:ℝ) ≤ milli h m := by exact_mod_cast hlo
    linarith

end Halfspace.Two.Table

namespace Halfspace.Two.Table

/-- Five upgraded contacts outside the matching range. -/
structure Extras : Prop where
  one8 : MixedAt 1 8 0.654
  one10 : MixedAt 1 10 0.7
  two4 : MixedAt 2 4 0.7
  three4 : MixedAt 3 4 0.7
  four4 : MixedAt 4 4 0.7

def Interior : Prop :=
  ∀ h m : ℕ, 2 ≤ h → 6 ≤ m → Even m → MixedAt h m (radius h m)

lemma one (extra : Extras) {m : ℕ} (hm : 4 ≤ m) (he : Even m) :
    MixedAt 1 m (radius 1 m) := by
  obtain ⟨j,hj⟩ := he
  rcases (show m=4 ∨ m=6 ∨ m=8 ∨ m=10 ∨ 12 ≤ m by omega) with h|h|h|h|h
  · rw [h]
    apply MixedAt.mono mixed_one_four
    norm_num [twoRadius,radius,milli]
  · rw [h]
    apply MixedAt.mono Lone.win6
    norm_num [twoRadius,radius,milli]
  · rw [h]
    apply MixedAt.mono extra.one8
    norm_num [radius,milli]
  · rw [h]
    exact MixedAt.mono extra.one10 (at_most _ _)
  · rw [show m=(j-1)+(j-1)+2 by omega]
    exact MixedAt.mono (Lone.win_large_at (by omega)) (at_most _ _)

lemma four (extra : Extras) {h : ℕ} (hh : 2 ≤ h) :
    MixedAt h 4 (radius h 4) := by
  refine MixedAt.mono ?_ (at_most h 4)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ 5 ≤ h by omega) with h2|h3|h4|h5
  · subst h; exact extra.two4
  · subst h; exact extra.three4
  · subst h; exact extra.four4
  · rcases Nat.even_or_odd h with he|he
    · exact MixedAt.mono (FourEven.wide hh he) (by rw [ite_eq_right (by omega : ¬h ≤ 4)])
    · exact MixedAt.mono (FourOdd.wide (by omega) he) (by rw [ite_eq_right (by omega : ¬h ≤ 4)])

theorem profiles (extra : Extras) (interior : Interior) : Profiles := by
  intro h m hh hm he
  rcases (show m=2 ∨ 4 ≤ m by obtain ⟨j,hj⟩ := he; omega) with h2|h4
  · subst m
    exact MixedAt.mono (mixed_two_lights_at hh) (at_most _ _)
  by_cases h1 : h=1
  · subst h; exact one extra h4 he
  rcases h4.eq_or_lt with h4|h4
  · subst m; exact four extra (by omega)
  exact interior h m (by omega) (by obtain ⟨j,hj⟩ := he; omega) he

end Halfspace.Two.Table
