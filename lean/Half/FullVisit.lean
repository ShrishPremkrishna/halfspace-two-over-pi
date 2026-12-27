import Half.FullScalar

/-! # A verified enumeration of multiplicity lists

A list has the multiplicities of the weights 1 to 8. The recursion picks
the multiplicity of the largest weight first, under a budget for the
energy d, the excess e (the sum of a²(a²-1)) and the odd count q. The
result is the list of all members of the zone that the test rejects. -/
namespace Halfspace.Two.Test.Full

def Settled (ms : List ℕ) : Prop :=
  ∀ {n : ℕ} (k : Fin n → ℤ), Matches (fun i => (k i).natAbs) (groupsOf 1 ms) → Stable k 0.70

def dOf : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, m::ms => a*a*m + dOf (a+1) ms
def eOf : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, m::ms => a*a*(a*a-1)*m + eOf (a+1) ms
def qOf : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, m::ms => a%2*m + qOf (a+1) ms

structure Zone where
  lo : ℕ
  hi : ℕ
  emax : ℕ
  num : ℕ
  den : ℕ
  low : ℕ
  qlo : ℕ
  qhi : ℕ
  top : ℕ

/-- Membership. The ratio conditions are e·den ≤ num·d and low·d ≤ 10e. -/
structure Zone.Has (z : Zone) (d e q : ℕ) : Prop where
  lo : z.lo ≤ d
  hi : d ≤ z.hi
  emax : e ≤ z.emax
  upper : e*z.den ≤ z.num*d
  lower : z.low*d ≤ 10*e
  qlo : z.qlo ≤ q
  qhi : q ≤ z.qhi
  even : d%2 = 0

def Zone.In (z : Zone) (ms : List ℕ) : Prop := z.Has (dOf 1 ms) (eOf 1 ms) (qOf 1 ms)

/-- Every second multiplicity of the weight one from n on. -/
def ones (test : List ℕ → Bool) (ms : List ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | f+1, n => bif test (n::ms) then ones test ms f (n+2) else (n::ms)::ones test ms f (n+2)

lemma ones_sound {test : List ℕ → Bool} {ms : List ℕ}
    (ht : ∀ m, test (m::ms) = true → Settled (m::ms)) {f n m : ℕ} (h₁ : n ≤ m)
    (h₂ : m%2 = n%2) (h₃ : m < n+2*f) : Settled (m::ms) ∨ m::ms ∈ ones test ms f n := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    rw [ones]
    by_cases he : m = n
    · subst m
      cases h : test (n::ms) with
      | true => exact .inl (ht n h)
      | false => right; simp
    · have hh := ih (n := n+2) (by omega) (by omega) (by omega)
      cases h : test (n::ms) with
      | true => exact hh
      | false => exact hh.imp_right (List.mem_cons_of_mem _)

def Zone.start (z : Zone) (skip d e q : ℕ) : ℕ :=
  max (max (z.lo-d) ((e*z.den+z.num-1)/z.num-d)) (max (z.qlo-q) skip)
def Zone.stop (z : Zone) (d e q : ℕ) : ℕ :=
  min (min (z.hi-d) (z.qhi-q)) (bif Nat.beq z.low 0 then z.hi else 10*e/z.low-d)

/-- The last step. Some weight from top+2 on must be present. -/
def Zone.tail (z : Zone) (test : List ℕ → Bool) (skip : ℕ → ℕ → List ℕ → ℕ)
    (d e q : ℕ) (ms : List ℕ) : List (List ℕ) :=
  bif Nat.beq (ms.drop z.top).sum 0 then [] else
    let s := z.start (skip d e ms) d e q
    let n := s+(s+d)%2
    ones test ms ((z.stop d e q+2-n)/2) n

structure Zone.Sound (z : Zone) (test : List ℕ → Bool) (skip : ℕ → ℕ → List ℕ → ℕ) : Prop where
  num : 0 < z.num
  test : ∀ ms, test ms = true → Settled ms
  skip : ∀ m ms, z.In (m::ms) → m < skip (dOf 2 ms) (eOf 2 ms) ms → Settled (m::ms)

lemma tail_sound {z : Zone} {test : List ℕ → Bool} {skip : ℕ → ℕ → List ℕ → ℕ}
    (hz : z.Sound test skip) {m : ℕ} {ms : List ℕ} (h : z.In (m::ms)) (hb : 0 < (ms.drop z.top).sum) :
    Settled (m::ms) ∨ m::ms ∈ z.tail test skip (dOf 2 ms) (eOf 2 ms) (qOf 2 ms) ms := by
  by_cases hs : m < skip (dOf 2 ms) (eOf 2 ms) ms
  · exact .inl (hz.skip m ms h hs)
  have hd : dOf 1 (m::ms) = m + dOf 2 ms := by simp [dOf]
  have he : eOf 1 (m::ms) = eOf 2 ms := by simp [eOf]
  have hq : qOf 1 (m::ms) = m + qOf 2 ms := by simp [qOf]
  unfold Zone.In at h
  rw [hd,he,hq] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  unfold Zone.tail
  have hb' : Nat.beq (ms.drop z.top).sum 0 = false := by
    cases hh : Nat.beq (ms.drop z.top).sum 0 with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true hh; omega
  rw [hb',Bool.cond_false]
  have hdiv : (eOf 2 ms*z.den+z.num-1)/z.num ≤ m+dOf 2 ms := by
    rw [Nat.div_le_iff_le_mul_add_pred hz.num]
    have := hz.num
    omega
  have hlow : m ≤ (bif Nat.beq z.low 0 then z.hi else 10*eOf 2 ms/z.low-dOf 2 ms) := by
    cases hh : Nat.beq z.low 0 with
    | true => rw [Bool.cond_true]; omega
    | false =>
      rw [Bool.cond_false]
      have h₀ : 0 < z.low := by
        by_contra! hn
        rw [show z.low = 0 by omega] at hh
        exact absurd hh (by decide)
      have : m+dOf 2 ms ≤ 10*eOf 2 ms/z.low :=
        (Nat.le_div_iff_mul_le h₀).mpr (by rw [Nat.mul_comm]; exact h₅)
      omega
  have hstart : z.start (skip (dOf 2 ms) (eOf 2 ms) ms) (dOf 2 ms) (eOf 2 ms) (qOf 2 ms) ≤ m := by
    unfold Zone.start; omega
  have hstop : m ≤ z.stop (dOf 2 ms) (eOf 2 ms) (qOf 2 ms) := by
    unfold Zone.stop; omega
  apply ones_sound (fun i hi => hz.test _ hi) <;> omega

/-- All multiplicities m, m+1, ... of one weight, as far as the budgets allow. -/
def tier (z : Zone) (next : ℕ → ℕ → ℕ → List ℕ → List (List ℕ)) (A W O : ℕ) (ms : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _, _, _ => []
  | f+1, m, d, e, q =>
    bif Nat.ble d z.hi && (Nat.ble e z.emax && Nat.ble q z.qhi) then
      next d e q (m::ms) ++ tier z next A W O ms f (m+1) (d+A) (e+W) (q+O)
    else []

lemma tier_mem {z : Zone} {next : ℕ → ℕ → ℕ → List ℕ → List (List ℕ)} {A W O : ℕ}
    {ms x : List ℕ} {f m d e q t : ℕ} (hm : m ≤ t) (hf : t < m+f)
    (hd : d+A*(t-m) ≤ z.hi) (he : e+W*(t-m) ≤ z.emax) (hq : q+O*(t-m) ≤ z.qhi)
    (hx : x ∈ next (d+A*(t-m)) (e+W*(t-m)) (q+O*(t-m)) (t::ms)) :
    x ∈ tier z next A W O ms f m d e q := by
  induction f generalizing m d e q with
  | zero => omega
  | succ f ih =>
    rw [tier]
    have hb : (Nat.ble d z.hi && (Nat.ble e z.emax && Nat.ble q z.qhi)) = true := by
      rw [Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le (by omega),Nat.ble_eq_true_of_le (by omega),
        Nat.ble_eq_true_of_le (by omega)⟩
    rw [hb,Bool.cond_true]
    apply List.mem_append.mpr
    by_cases h : m = t
    · subst t
      left
      simpa using hx
    · right
      have hs (B : ℕ) : B+B*(t-(m+1)) = B*(t-m) := by
        rw [show t-m = (t-(m+1))+1 by omega,Nat.mul_succ,Nat.add_comm]
      have h₁ := hs A
      have h₂ := hs W
      have h₃ := hs O
      apply ih (m := m+1) (by omega) (by omega)
      · rw [Nat.add_assoc,h₁]; exact hd
      · rw [Nat.add_assoc,h₂]; exact he
      · rw [Nat.add_assoc,h₃]; exact hq
      · rw [Nat.add_assoc,h₁,Nat.add_assoc,h₂,Nat.add_assoc,h₃]; exact hx

/-- Weights a+1 down to 2, then the ones. -/
def sweep (z : Zone) (test : List ℕ → Bool) (skip : ℕ → ℕ → List ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, d, e, q, ms => z.tail test skip d e q ms
  | a+1, d, e, q, ms =>
    let A := (a+2)*(a+2)
    tier z (sweep z test skip a) A (A*(A-1)) (a%2) ms (z.hi/A+1) 0 d e q

lemma sums_append (xs ms : List ℕ) (a : ℕ) :
    dOf a (xs++ms) = dOf a xs + dOf (a+xs.length) ms ∧
    eOf a (xs++ms) = eOf a xs + eOf (a+xs.length) ms ∧
    qOf a (xs++ms) = qOf a xs + qOf (a+xs.length) ms := by
  induction xs generalizing a with
  | nil => simp [dOf,eOf,qOf]
  | cons x xs ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (a+1)
    simp only [List.cons_append,List.length_cons,dOf,eOf,qOf,h₁,h₂,h₃,
      show a+1+xs.length = a+(xs.length+1) by omega]
    omega

theorem sweep_sound {z : Zone} {test : List ℕ → Bool} {skip : ℕ → ℕ → List ℕ → ℕ}
    (hz : z.Sound test skip) {a : ℕ} {xs ms : List ℕ} (hl : xs.length = a+1)
    (h : z.In (xs++ms)) (hb : 0 < ((xs++ms).drop (z.top+1)).sum) :
    Settled (xs++ms) ∨ xs++ms ∈
      sweep z test skip a (dOf (a+2) ms) (eOf (a+2) ms) (qOf (a+2) ms) ms := by
  induction a generalizing xs ms with
  | zero =>
    obtain ⟨m,rfl⟩ := List.length_eq_one_iff.mp hl
    rw [sweep]
    exact tail_sound hz h (by simpa using hb)
  | succ a ih =>
    obtain ⟨ys,m,rfl⟩ : ∃ ys m, xs = ys++[m] := by
      rcases List.eq_nil_or_concat xs with rfl|⟨ys,m,rfl⟩
      · simp at hl
      · exact ⟨ys,m,by simp⟩
    have hy : ys.length = a+1 := by simpa using hl
    have e₀ : ys++[m]++ms = ys++(m::ms) := by simp
    rw [e₀] at h hb ⊢
    rcases ih hy h hb with hs|hs
    · exact .inl hs
    right
    obtain ⟨h₁,h₂,h₃⟩ := sums_append ys (m::ms) 1
    rw [hy,show 1+(a+1) = a+2 by omega] at h₁ h₂ h₃
    unfold Zone.In at h
    rw [h₁,h₂,h₃] at h
    have hd := h.hi
    have he := h.emax
    have hq := h.qhi
    simp only [dOf,eOf,qOf] at hd he hq hs
    have ho : (a+2)%2 = a%2 := by omega
    have hi : a+2+1 = a+1+2 := by omega
    rw [ho,hi] at hq hs
    rw [hi] at hd he hs
    rw [sweep]
    have hA : 0 < (a+2)*(a+2) := by positivity
    dsimp only
    generalize (a+2)*(a+2) = A at hA hd he hs ⊢
    generalize A*(A-1) = W at he hs ⊢
    generalize a%2 = O at hq hs ⊢
    refine tier_mem (t := m) (Nat.zero_le _) ?_ ?_ ?_ ?_ ?_
    · have := (Nat.le_div_iff_mul_le hA (x := m) (y := z.hi)).mpr
        (by rw [Nat.mul_comm]; omega)
      omega
    · rw [Nat.sub_zero]; omega
    · rw [Nat.sub_zero]; omega
    · rw [Nat.sub_zero]; omega
    · rw [Nat.sub_zero,Nat.add_comm _ (A*m),Nat.add_comm _ (W*m),Nat.add_comm _ (O*m)]
      exact hs

end Halfspace.Two.Test.Full
