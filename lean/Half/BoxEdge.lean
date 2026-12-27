import Half.BoxPrice

/-! Pointwise consequences of the simultaneous guard tests. -/
namespace Halfspace.Two.Sel.Middle.Packed

structure Ready (a : Param) (r : Row) : Prop where
  lo : 140 ≤ r.start
  hi : r.start ≤ a.last
  radius : r.l < r.r ∧ r.r ≤ L
  delay_eq : r.waitN = delay a r.r
  center : centerOK a r.l r.r (r.start*grid) = true
  vals : ∃ vs : List Nat, r.vals = vs.map (potWord (r.start-140))
  bell : r.gs = bellWord r.l
  right : Cost a r.endR (scalarPrice a false r.l A 0 2)
  left : Cost a r.startL (scalarPrice a true r.l A 0 2)

variable {a : Param} {r s : Row} {e : Transition} {F G : Nat → Nat}

theorem Ready.bound (hr : Ready a r) (k f i : Nat) : lane 32 i (slot r k f) ≤ 655350 :=
  (slot_lane _ _ _ _ hr.vals).1

theorem Ready.value (hr : Ready a r) (k f i : Nat) :
    lane 32 i (slot r k f) = V r (max r.start (i+140)) k f := by
  have h := hr.lo
  rw [(slot_lane _ _ _ i hr.vals).2,
      show max (r.start-140) i = max r.start (i+140)-140 by omega]
  rfl

theorem dest_cost (hs : Ready a s) {p : Nat} (hp : Cost a p G) (k f i : Nat)
    (hi : i+140 ≤ a.last) :
    let z := max s.start (i+140)
    let dest := clipLeft p (s.start-140) + slot s k f
    lane 32 i dest = G z + V s z k f ∧ lane 32 i dest ≤ 20*2^24+655350 := by
  have h₀ := hs.lo
  have h₁ := hs.hi
  have he (j : Nat) (hj : j ≤ i) :
      lane 32 j (clipLeft p (s.start-140)) = G (max s.start (j+140)) ∧
      lane 32 j (clipLeft p (s.start-140)) ≤ 20*2^24 := by
    rw [lane_clip, show max s.start (j+140) = max (s.start-140) j + 140 by omega]
    exact hp _ (by omega)
  dsimp only
  rw [lane_add]
  · exact ⟨congrArg₂ (· + ·) (he i (by omega)).1 (hs.value k f i),
      Nat.add_le_add (he i (by omega)).2 (hs.bound k f i)⟩
  · intro j hj
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (he j hj).2 (hs.bound k f j)) (by decide)

theorem edge_cost (hs : Ready a s) (hrp : Cost a e.right F) (hlp : Cost a e.left G)
    (f i δ : Nat) (hi : i+δ+140 ≤ a.last) :
    let z := max s.start (i+δ+140)
    let k := nextDelay r e f
    let dest := clipLeft e.left (s.start-140) + slot s e.need k
    let sum := e.right + (dest >>> (32*δ))
    lane 32 i sum = F (i+140) + (G z + V s z e.need k) ∧ lane 32 i sum < 2^31 := by
  dsimp only
  have he (j : Nat) (hj : j ≤ i) :=
    dest_cost hs hlp e.need (nextDelay r e f) (j+δ) (by omega)
  have hb (j : Nat) (hj : j ≤ i) :=
    Nat.add_le_add (hrp j (by omega)).2 (he j hj).2
  rw [lane_add]
  · rw [lane_shr]
    exact ⟨congrArg₂ (· + ·) (hrp i (by omega)).1 (he i (by omega)).1,
      Nat.lt_of_le_of_lt (hb i (by omega)) (by decide)⟩
  · intro j hj
    rw [lane_shr]
    exact Nat.lt_of_le_of_lt (hb j hj) (by decide)

theorem guard_hit {p n f b : Nat} (hf : f < n)
    (h : (guardAcross a r s e p n).testBit b = true) :
    (guardWord (a.last+1-140) + slot r e.allow f - e.right -
      ((p+slot s e.need (nextDelay r e f)) >>> (32*timeShift a s e f))).testBit b = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [guardAcross, Nat.testBit_and, Bool.and_eq_true] at h
    by_cases he : f = n
    · subst f; exact h.1
    · exact ih (by omega) h.2

theorem pointwise (hr : Ready a r) (hs : Ready a s)
    (hrp : Cost a e.right F) (hlp : Cost a e.left G) {n t f : Nat}
    (ht : r.start ≤ t) (hz : max s.start (t+timeShift a s e f) ≤ a.last) (hf : f < n)
    (h : let maskBits := guardWord (a.last+1-140) >>> (32*(r.start-140)) <<< (32*(r.start-140))
         maskBits &&& guardAcross a r s e (clipLeft e.left (s.start-140)) n = maskBits) :
    let z := max s.start (t+timeShift a s e f)
    F t + G z + V s z e.need (nextDelay r e f) ≤ V r t e.allow f := by
  let i := t-140
  let δ := timeShift a s e f
  have ht₀ := hr.lo
  have ht₁ : i+140 = t := by unfold i; omega
  have hδ : i+δ+140 ≤ a.last := by unfold δ; omega
  have hi : i < a.last+1-140 := by omega
  have ho : r.start-140 ≤ i := by omega
  have hm := congrArg (fun w : Nat => w.testBit (32*i+31)) h
  simp only [Nat.testBit_and, guard_bit hi ho, Bool.true_and] at hm
  have hw := guard_hit hf hm
  rw [Nat.sub_sub] at hw
  have hc := guard_le hi
    (fun j _ => Nat.lt_of_le_of_lt (hr.bound e.allow f j) (by decide))
    (fun j hj => (edge_cost (r := r) hs hrp hlp f j δ (by omega)).2) hw
  rw [(edge_cost (r := r) hs hrp hlp f i δ hδ).1,
      show i+δ+140 = t+timeShift a s e f by unfold δ; omega, ht₁, ← Nat.add_assoc] at hc
  exact hc

theorem no_move {shift adv need allow : Nat} (hr : Ready a r)
    (h : r.start + shift > a.last) :
    ScalarEdge a r s shift adv need allow F G := by
  have := hr.hi
  refine ⟨by omega, ?_⟩
  intro t f ht _ _ _
  dsimp only
  split <;> omega

theorem scalar_edge (hr : Ready a r) (hs : Ready a s)
    (hrp : Cost a e.right F) (hlp : Cost a e.left G) (h : edgeOK a r s e = true) :
    ScalarEdge a r s e.shift e.adv e.need e.allow F G := by
  unfold edgeOK at h
  split at h
  · contradiction
  · rename_i h₀
    split at h
    · rename_i h₁
      exact no_move hr h₁
    · have hne := Nat.pos_of_ne_zero (mt beq_iff_eq.mpr h₀)
      refine ⟨hne, ?_⟩
      intro t f ht _ hf hf'
      dsimp only
      intro hz
      have hfn : f < (if s.r ≤ 750000 then e.adv+1 else 6) := by
        split
        · rename_i hsr
          exact Nat.lt_succ_of_le (hf' hsr)
        · omega
      exact pointwise hr hs hrp hlp ht hz hfn (eq_of_beq h)

theorem scalar_short (ha : Domain a) (hr : Ready a r) (hs : Ready a s) {m y x : Nat}
    (h : shortOK a lines (basis a true) (basis a false) r s m y x = true) :
    ScalarShort a r s m y x := by
  simp only [shortOK, ScalarShort] at h ⊢
  split
  · trivial
  · rename_i hbad
    rw [ite_eq_right hbad] at h
    split at h
    · rename_i hfar
      exact no_move hr hfar
    · simp only [hr.bell, hs.bell] at h
      exact scalar_edge hr hs (cost_price ha false _ _ _ _) (cost_price ha true _ _ _ _) h

theorem scalar_steps (ha : Domain a) (hr : Ready a r) (hs : Ready a s) {m lo d k x : Nat}
    (h : stepsOK a lines (basis a true) (basis a false) r s m lo d k x = true) :
    ScalarSteps a r s m lo d k x := by
  induction k generalizing x with
  | zero => rw [stepsOK] at h; contradiction
  | succ k ih =>
    rw [ScalarSteps]
    rw [stepsOK] at h
    split
    · trivial
    · rename_i hx
      simp only [ite_eq_right hx, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact ⟨scalar_short ha hr hs h.1, h.2.imp_right ih⟩

theorem scalar_masses (ha : Domain a) (hr : Ready a r) (hs : Ready a s) {k m : Nat}
    (h : massesOK a lines (basis a true) (basis a false) r s k m = true) :
    ScalarMasses a r s k m := by
  induction k generalizing m with
  | zero => rw [massesOK] at h; contradiction
  | succ k ih =>
    simp only [ScalarMasses, massesOK] at h ⊢
    split
    · rename_i hfar
      rw [ite_eq_left hfar] at h
      exact scalar_edge hr hs hr.right hs.left h
    · rename_i hnear
      rw [ite_eq_right hnear, Bool.and_eq_true] at h
      exact ⟨scalar_steps ha hr hs h.1, ih h.2⟩

end Halfspace.Two.Sel.Middle.Packed
