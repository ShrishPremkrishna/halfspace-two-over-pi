import Half.FullBlock
import Half.TestMidAuto
import Half.TestZero

/-! # The intermediate range on multiplicity lists

The comparison is linear in the energy d once the larger weights are
fixed, so the enumeration can start at the first d that fails. -/
namespace Halfspace.Two.Test.Full
open Finset Real

/-- An upper bound for 365 √Q + 5000, Q the sum of a²(a²-1)². -/
def sixthRoot (ms : List ℕ) : ℕ :=
  let q := 10000*tally (fun x => x*x*(x*x-1)^2) 1 ms
  365*rootBy q (rootGuess q)/100+5001

/-- An upper bound for the sum of the two largest weights, whatever c is. -/
def pairAt (c : ℕ) (ms : List ℕ) : ℕ := 2*c+tally (fun x => x-c) 1 ms

/-- The best c, but at least 1, so that the ones do not matter. -/
def pairTop (ms : List ℕ) : ℕ := pairAt (max 1 (heavy 2 1 ms)) ms

def Bins (S p d e : ℕ) : Prop :=
  (10000*p^2 ≤ 784*d ∧ 62*d+S < 116*e) ∨ (10000*p^2 ≤ 1225*d ∧ 68*d+S < 116*e) ∨
    87*d+S < 116*e

noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {ms : List ℕ}

lemma rootGuess_pos (x : ℕ) : 0 < rootGuess x := by unfold rootGuess; positivity

lemma Fitting.sixth (h : Fitting k ms) :
    1000*(0.365*√(sixthError k)+5) ≤ sixthRoot ms := by
  let Q := tally (fun x => x*x*(x*x-1)^2) 1 ms
  have hQ : sixthError k = Q := by
    unfold Q
    rw [← h.sum _ (by simp),sixthError]
    push_cast
    apply sum_congr rfl
    intro i _
    have ha : ((k i).natAbs : ℝ)*(k i).natAbs = vec k i ^ 2 := by
      unfold vec
      rw [Nat.cast_natAbs,Int.cast_abs,← sq,sq_abs]
    by_cases hz : (k i).natAbs = 0
    · have : k i = 0 := Int.natAbs_eq_zero.mp hz
      simp [vec,this]
    · have h1 : 1 ≤ (k i).natAbs*(k i).natAbs := Nat.mul_pos (by omega) (by omega)
      rw [Nat.cast_sub h1]
      push_cast
      rw [ha]
  let r := rootBy (10000*Q) (rootGuess (10000*Q))
  have hr : 10000*Q ≤ r^2 := rootBy_valid _ (rootGuess_pos _)
  have hr' : 10000*(Q:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast hr
  have hs : 100*√(Q:ℝ) ≤ r := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg r)
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hr']
  have hd : 365*r < (365*r/100+1)*100 := by omega
  have hd' : 365*(r:ℝ) < (((365*r/100 : ℕ):ℝ)+1)*100 := by exact_mod_cast hd
  rw [hQ]
  change _ ≤ ((365*r/100+5001 : ℕ):ℝ)
  push_cast
  linarith only [hs,hd']

lemma Fitting.limit (h : Fitting k ms) {c : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hp : (pairAt c ms : ℝ)^2 ≤ H^2*dOf 1 ms) : PairLimit k H := by
  intro i j hij
  have h₁ := h.pair c hij
  have h₂ : (((k i).natAbs:ℝ)+(k j).natAbs) ≤ pairAt c ms := by
    unfold pairAt
    exact_mod_cast h₁
  have ha (i : Fin n) : |vec k i| = ((k i).natAbs:ℝ) := by
    unfold vec; rw [Nat.cast_natAbs,Int.cast_abs]
  rw [ha,ha]
  refine h₂.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow,sq_sqrt (by rw [h.mass]; positivity),h.mass]
  exact hp

lemma Fitting.form (h : Fitting k ms) (he : dOf 1 ms%2 = 0) : EvenForm k :=
  even_of_total k (by rw [h.parity]; omega)

theorem middle_stable {b c : ℕ} (h : Fitting k ms) (hb : 3 ≤ b) (h₁ : (ms.drop b).sum = 0)
    (h₂ : 0 < (ms.drop (b-1)).sum) (hd : 162 ≤ dOf 1 ms) (hq : 24 ≤ qOf 1 ms)
    (hev : dOf 1 ms%2 = 0) (hs : 16*b^2 ≤ dOf 1 ms)
    (hl : 11*dOf 1 ms ≤ 10*eOf 1 ms) (hr : 5*eOf 1 ms ≤ 16*dOf 1 ms)
    (hp : 61*b^2 ≤ eOf 1 ms ∨ Bins (sixthRoot ms) (pairAt c ms) (dOf 1 ms) (eOf 1 ms)) :
    Stable k 0.70 := by
  have ha (i : Fin n) : |vec k i| = ((k i).natAbs:ℝ) := by
    unfold vec; rw [Nat.cast_natAbs,Int.cast_abs]
  have hs' : 16*(b:ℝ)^2 ≤ dOf 1 ms := by exact_mod_cast hs
  have hl' : 11*(dOf 1 ms:ℝ) ≤ 10*eOf 1 ms := by exact_mod_cast hl
  have hr' : 5*(eOf 1 ms:ℝ) ≤ 16*dOf 1 ms := by exact_mod_cast hr
  refine uniform_middle (b := (b:ℝ)) (h.form hev) (by rw [h.mass]; exact_mod_cast hd)
    (by exact_mod_cast hb) (fun i => by rw [ha]; exact_mod_cast h.cap h₁ i) ?_
    (by rw [h.odd]; exact hq) (by rw [h.mass]; exact hs')
    (by rw [h.mass,h.excess]; linarith only [hl'])
    (by rw [h.mass,h.excess]; linarith only [hr']) ?_
  · obtain ⟨i,hi⟩ := h.exists_over.mp h₂
    have := h.cap h₁ i
    refine ⟨i,?_⟩
    rw [ha]
    exact_mod_cast (show (k i).natAbs = b by omega)
  rw [h.mass,h.excess,add_sub_cancel_left]
  rcases hp with hp|hp
  · left; exact_mod_cast hp
  right
  have h₆ := h.sixth
  unfold MiddlePass
  rw [h.mass]
  rcases hp with ⟨hp,hc⟩|⟨hp,hc⟩|hc
  · have hp' : 10000*(pairAt c ms:ℝ)^2 ≤ 784*dOf 1 ms := by exact_mod_cast hp
    have hc' : 62*(dOf 1 ms:ℝ)+sixthRoot ms < 116*eOf 1 ms := by exact_mod_cast hc
    exact .inl ⟨h.limit (c := c) (by norm_num) (by linarith only [hp']),by linarith only [h₆,hc']⟩
  · have hp' : 10000*(pairAt c ms:ℝ)^2 ≤ 1225*dOf 1 ms := by exact_mod_cast hp
    have hc' : 68*(dOf 1 ms:ℝ)+sixthRoot ms < 116*eOf 1 ms := by exact_mod_cast hc
    exact .inr (.inl ⟨h.limit (c := c) (by norm_num) (by linarith only [hp']),by linarith only [h₆,hc']⟩)
  · have hc' : 87*(dOf 1 ms:ℝ)+sixthRoot ms < 116*eOf 1 ms := by exact_mod_cast hc
    exact .inr (.inr (by linarith only [h₆,hc']))

end

/-- One leaf of the intermediate range. -/
def middleTest (ms : List ℕ) : Bool :=
  let d := dOf 1 ms
  let e := eOf 1 ms
  bif Nat.ble (11*d) (10*e) && Nat.ble (5*e) (16*d) then
    let b := heavy 1 1 ms
    let S := sixthRoot ms
    let p := pairTop ms
    decide (3 ≤ b ∧ (ms.drop b).sum = 0 ∧ 0 < (ms.drop (b-1)).sum ∧ 162 ≤ d ∧
      24 ≤ qOf 1 ms ∧ d%2 = 0 ∧ 16*b^2 ≤ d) &&
      (Nat.ble (61*b^2) e || (Nat.ble (10000*p^2) (784*d) && Nat.blt (62*d+S) (116*e) ||
        (Nat.ble (10000*p^2) (1225*d) && Nat.blt (68*d+S) (116*e) || Nat.blt (87*d+S) (116*e))))
  else false

theorem middleTest_settled {ms : List ℕ} (h : middleTest ms = true) : Settled ms := by
  intro n k hk
  unfold middleTest at h
  dsimp only at h
  cases hc : Nat.ble (11*dOf 1 ms) (10*eOf 1 ms) && Nat.ble (5*eOf 1 ms) (16*dOf 1 ms) with
  | false => rw [hc,Bool.cond_false] at h; exact absurd h Bool.false_ne_true
  | true =>
    rw [hc,Bool.cond_true,Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := h
    obtain ⟨hb,ho,hx,hd,hq,he,hs⟩ := of_decide_eq_true h₁
    rw [Bool.and_eq_true] at hc
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h₂ hc
    exact middle_stable hk hb ho hx hd hq he hs hc.1 hc.2 h₂

/-- The first d that the intermediate theorem leaves open. -/
def middleFrom (lo S p e : ℕ) : ℕ :=
  let s := max (max lo ((5*e+15)/16)) ((116*e-S-1)/87+1)
  let t := bif Nat.ble p (1225*s) then max s ((116*e-S-1)/68+1) else s
  bif Nat.ble p (784*t) then max t ((116*e-S-1)/62+1) else t

lemma middleFrom_bins {lo S p e d : ℕ} (h₀ : lo ≤ d) (h₁ : 5*e ≤ 16*d) (hd : 0 < d)
    (h : d < middleFrom lo S (10000*p^2) e) : Bins S p d e := by
  unfold middleFrom at h
  dsimp only at h
  let P := 10000*p^2
  let s := max (max lo ((5*e+15)/16)) ((116*e-S-1)/87+1)
  let t := bif Nat.ble P (1225*s) then max s ((116*e-S-1)/68+1) else s
  change d < bif Nat.ble P (784*t) then max t ((116*e-S-1)/62+1) else t at h
  by_cases h₂ : d < s
  · have : d < max (max lo ((5*e+15)/16)) ((116*e-S-1)/87+1) := h₂
    exact .inr (.inr (by omega))
  by_cases h₃ : d < t
  · have h₃' : d < bif Nat.ble P (1225*s) then max s ((116*e-S-1)/68+1) else s := h₃
    cases hb : Nat.ble P (1225*s) with
    | false => rw [hb,Bool.cond_false] at h₃'; exact absurd h₃' h₂
    | true =>
      rw [hb,Bool.cond_true] at h₃'
      have hp := Nat.le_of_ble_eq_true hb
      change 10000*p^2 ≤ _ at hp
      exact .inr (.inl ⟨by omega,by omega⟩)
  cases hb : Nat.ble P (784*t) with
  | false => rw [hb,Bool.cond_false] at h; exact absurd h h₃
  | true =>
    rw [hb,Bool.cond_true] at h
    have hp := Nat.le_of_ble_eq_true hb
    change 10000*p^2 ≤ _ at hp
    exact .inl ⟨by omega,by omega⟩

/-- Only when b is the largest weight. The list starts with the weight 2. -/
def middleSkip (b lo d e : ℕ) (ms : List ℕ) : ℕ :=
  bif Nat.beq (ms.drop (b-1)).sum 0 && Nat.blt 0 (ms.drop (b-2)).sum then
    middleFrom lo (sixthRoot (0::ms)) (10000*pairTop (0::ms)^2) e-d
  else 0

/-- b is the largest weight, d ≥ 400 and d ≥ 16b². -/
def zoneMiddle (b : ℕ) : Zone where
  lo := max 400 (16*b^2)
  hi := 10*(61*b^2-1)/11
  emax := 61*b^2-1
  num := 16
  den := 5
  low := 11
  qlo := 24
  qhi := 10000
  top := b-2

theorem zoneMiddle_sound {b : ℕ} (hb : 3 ≤ b) {test : List ℕ → Bool}
    (ht : ∀ ms, test ms = true → Settled ms) :
    (zoneMiddle b).Sound test (middleSkip b (max 400 (16*b^2))) := by
  refine ⟨by norm_num [zoneMiddle],ht,?_⟩
  intro m ms hz hm n k hk
  unfold middleSkip at hm
  cases hc : Nat.beq (ms.drop (b-1)).sum 0 && Nat.blt 0 (ms.drop (b-2)).sum with
  | false => rw [hc,Bool.cond_false] at hm; omega
  | true =>
    rw [hc,Bool.cond_true] at hm
    rw [Bool.and_eq_true,Nat.blt_eq] at hc
    have hs : sixthRoot (0::ms) = sixthRoot (m::ms) := by simp [sixthRoot,tally]
    have hp : pairTop (0::ms) = pairAt (max 1 (heavy 2 1 (0::ms))) (m::ms) := by
      unfold pairTop pairAt
      simp [tally]
    have hd : dOf 1 (m::ms) = m + dOf 2 ms := by simp [dOf]
    have he : eOf 1 (m::ms) = eOf 2 ms := by simp [eOf]
    have d₁ : (m::ms).drop b = ms.drop (b-1) := by
      rw [show b = (b-1)+1 by omega]; rfl
    have d₂ : (m::ms).drop (b-1) = ms.drop (b-2) := by
      rw [show b-1 = (b-2)+1 by omega]; rfl
    have h₁ := hz.lo
    have h₂ := hz.upper
    have h₃ := hz.lower
    have h₄ := hz.qlo
    have h₅ := hz.even
    change max 400 (16*b^2) ≤ _ at h₁
    change _*5 ≤ 16*_ at h₂
    change 11*_ ≤ _ at h₃
    change 24 ≤ _ at h₄
    refine middle_stable (b := b) (c := max 1 (heavy 2 1 (0::ms))) hk hb
      (by rw [d₁]; exact Nat.eq_of_beq_eq_true hc.1) (by rw [d₂]; exact hc.2)
      (by omega) h₄ h₅ (by omega) h₃ (by omega) (.inr ?_)
    rw [← hs,← hp]
    refine middleFrom_bins h₁ (by omega) (by omega) ?_
    rw [he,hd]
    omega

end Halfspace.Two.Test.Full
