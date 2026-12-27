import Half.FullMiddle
import Half.FullTables

/-! # The zones between the finite table and the uniform theorems -/
namespace Halfspace.Two.Test.Full

/-- The test of one leaf. Two odd entries or none need other certificates. -/
def zoneTest (σ : ℕ) (ms : List ℕ) : Bool :=
  middleTest ms || (Nat.ble 4 (qOf 1 ms) &&
    (scalarTest sharedWide σ sharedAll ms || scalarTest sharedCells σ sharedAll ms))

lemma zoneTest_settled {σ : ℕ} (hσ : 0 < σ) (ms : List ℕ) (h : zoneTest σ ms = true) :
    Settled ms := by
  unfold zoneTest at h
  rw [Bool.or_eq_true,Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h with h|⟨_,h|h⟩
  · exact middleTest_settled h
  · exact fun k hk => scalar_stable hk hσ sharedWide_ok sharedAll_valid h
  · exact fun k hk => scalar_stable hk hσ sharedCells_ok sharedAll_valid h

def noSkip (_ _ : ℕ) (_ : List ℕ) : ℕ := 0

lemma plain_sound {z : Zone} {σ : ℕ} (hn : 0 < z.num) (hσ : 0 < σ) :
    z.Sound (zoneTest σ) noSkip :=
  ⟨hn,zoneTest_settled hσ,fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-- 162 ≤ d ≤ 306, ratio at most 8, at least two odd entries. -/
def zoneLow (d : ℕ) : Zone := ⟨d,d,7*d,7,1,0,1,10000,1⟩
/-- 308 ≤ d ≤ 398, ratio at most 4.2, at least 24 odd entries. -/
def zoneHigh (d : ℕ) : Zone := ⟨d,d,16*d/5,16,5,0,24,10000,1⟩
/-- d from 308 to h, exactly q odd entries. -/
def zoneOdd (q h : ℕ) : Zone := ⟨308,h,7*h,7,1,0,q,q,1⟩
/-- 400 ≤ d < 16b², b the largest weight. -/
def zoneBig (b : ℕ) : Zone := ⟨400,16*b^2-2,16*(16*b^2-2)/5,16,5,0,24,10000,b-2⟩
/-- No odd entry, 162 ≤ d ≤ 398. -/
def zoneNone : Zone := ⟨162,398,7*398,7,1,0,0,0,1⟩

/-- Everything the enumeration of a zone leaves over is stable. The weights
above a+1 are absent. -/
def Cleared (z : Zone) (test : List ℕ → Bool) (skip : ℕ → ℕ → List ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ ms ∈ sweep z test skip a 0 0 0 (List.replicate (7-a) 0), Settled ms

lemma sums_zero (n a : ℕ) : dOf a (List.replicate n 0) = 0 ∧ eOf a (List.replicate n 0) = 0 ∧
    qOf a (List.replicate n 0) = 0 := by
  induction n generalizing a with
  | zero => simp [dOf,eOf,qOf]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (a+1)
    simp [List.replicate_succ,dOf,eOf,qOf,h₁,h₂,h₃]

lemma split_zeros {ms : List ℕ} {b : ℕ} (h : (ms.drop b).sum = 0) :
    ms = ms.take b ++ List.replicate (ms.length-b) 0 := by
  conv_lhs => rw [← List.take_append_drop b ms]
  congr 1
  rw [← List.length_drop]
  exact List.eq_replicate_iff.mpr ⟨rfl,List.sum_eq_zero_iff.mp h⟩

lemma Cleared.settle {z : Zone} {test : List ℕ → Bool} {skip : ℕ → ℕ → List ℕ → ℕ} {a : ℕ}
    (hc : Cleared z test skip a) (hz : z.Sound test skip) {ms : List ℕ} (hl : ms.length = 8)
    (ha : a ≤ 7) (h : z.In ms) (hb : 0 < (ms.drop (z.top+1)).sum)
    (h₀ : (ms.drop (a+1)).sum = 0) : Settled ms := by
  have he := split_zeros h₀
  rw [hl,show 8-(a+1) = 7-a by omega] at he
  rw [he] at h hb ⊢
  obtain ⟨h₁,h₂,h₃⟩ := sums_zero (7-a) (a+2)
  rcases sweep_sound hz (a := a) (by simp [hl]; omega) h hb with hs|hs
  · exact fun _ k hk => hs k hk
  · rw [h₁,h₂,h₃] at hs
    exact fun _ k hk => hc _ hs k hk


/-- Coverage is compositional: the expensive kernel reductions can be kept
in separate declarations for disjoint windows of odd counts or masses. -/
def Covered (z : Zone) (test : List ℕ → Bool) (skip : ℕ → ℕ → List ℕ → ℕ) (a : ℕ) : Prop :=
  z.Sound test skip → ∀ {ms : List ℕ}, ms.length = 8 → a ≤ 7 → z.In ms →
    0 < (ms.drop (z.top+1)).sum → (ms.drop (a+1)).sum = 0 → Settled ms

section
variable {z : Zone} {test : List ℕ → Bool} {skip : ℕ → ℕ → List ℕ → ℕ} {a : ℕ}

lemma Cleared.covered (h : Cleared z test skip a) : Covered z test skip a :=
  fun hz _ hl ha hm hb h₀ => h.settle hz hl ha hm hb h₀

lemma Covered.splitQ (c : ℕ) (hl : z.qlo ≤ c+1) (hr : c ≤ z.qhi)
    (left : Covered {z with qhi := c} test skip a)
    (right : Covered {z with qlo := c+1} test skip a) : Covered z test skip a := by
  intro hz ms hlen ha h hb h₀
  by_cases hq : qOf 1 ms ≤ c
  · refine left ⟨hz.num,hz.test,?_⟩ hlen ha ?_ hb h₀
    · intro m xs hx
      exact hz.skip m xs ⟨hx.lo,hx.hi,hx.emax,hx.upper,hx.lower,hx.qlo,hx.qhi.trans hr,hx.even⟩
    · exact ⟨h.lo,h.hi,h.emax,h.upper,h.lower,h.qlo,hq,h.even⟩
  · refine right ⟨hz.num,hz.test,?_⟩ hlen ha ?_ hb h₀
    · intro m xs hx
      exact hz.skip m xs ⟨hx.lo,hx.hi,hx.emax,hx.upper,hx.lower,hl.trans hx.qlo,hx.qhi,hx.even⟩
    · exact ⟨h.lo,h.hi,h.emax,h.upper,h.lower,Nat.lt_of_not_ge hq,h.qhi,h.even⟩

lemma Covered.splitD (c : ℕ) (hl : z.lo ≤ c+1) (hr : c ≤ z.hi)
    (hn : z.num = 7) (hd : z.den = 1) (he : 7*c ≤ z.emax)
    (left : Covered {z with hi := c, emax := 7*c} test skip a)
    (right : Covered {z with lo := c+1} test skip a) : Covered z test skip a := by
  intro hz ms hlen ha h hb h₀
  by_cases hc : dOf 1 ms ≤ c
  · refine left ⟨hz.num,hz.test,?_⟩ hlen ha ?_ hb h₀
    · intro m xs hx
      exact hz.skip m xs ⟨hx.lo,hx.hi.trans hr,hx.emax.trans he,hx.upper,hx.lower,hx.qlo,hx.qhi,hx.even⟩
    · have hu := h.upper
      rw [hn,hd,mul_one] at hu
      exact ⟨h.lo,hc,hu.trans (Nat.mul_le_mul_left 7 hc),h.upper,h.lower,h.qlo,h.qhi,h.even⟩
  · refine right ⟨hz.num,hz.test,?_⟩ hlen ha ?_ hb h₀
    · intro m xs hx
      exact hz.skip m xs ⟨hl.trans hx.lo,hx.hi,hx.emax,hx.upper,hx.lower,hx.qlo,hx.qhi,hx.even⟩
    · exact ⟨Nat.lt_of_not_ge hc,h.hi,h.emax,h.upper,h.lower,h.qlo,h.qhi,h.even⟩
end

/-- The replay files, one statement for each part. -/
structure Replays : Prop where
  low : ∀ d, 162 ≤ d → d ≤ 306 → d%2 = 0 → Covered (zoneLow d) (zoneTest 14) noSkip 7
  high : ∀ d, 308 ≤ d → d ≤ 398 → d%2 = 0 → Covered (zoneHigh d) (zoneTest 20) noSkip 7
  two : Covered (zoneOdd 2 798) (zoneTest 20) noSkip 7
  four : Covered (zoneOdd 4 598) (zoneTest 20) noSkip 7
  six : Covered (zoneOdd 6 348) (zoneTest 20) noSkip 7
  big : ∀ b, 6 ≤ b → b ≤ 7 → Covered (zoneBig b) (zoneTest 20) noSkip (b-1)
  middle : ∀ b, 3 ≤ b → b ≤ 7 →
    Covered (zoneMiddle b) (zoneTest 20) (middleSkip b (max 400 (16*b^2))) (b-1)
  none : ∀ ms ∈ sweep zoneNone (fun _ => false) noSkip 7 0 0 0 [],
    (tally (fun x => x/2) 1 ms)%2 = 1 → Settled ms

end Halfspace.Two.Test.Full
