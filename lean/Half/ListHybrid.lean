import Half.ListTilt

/-! # A finite test combining the two-frequency and moment estimates -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {k : Fin n → ℤ} {b v : Fin n → ℝ}

structure Hybrid where
  plan : LightPlan
  mix : Mix
  delta : ℤ
  eta : ℤ
  pair : ℤ
  many : ℤ
  tilts : List (ℕ × ℕ × ℕ × TiltCert)

def Hybrid.entry (h : Hybrid) (g : Groups) (x y z : ℕ) : Bool :=
  h.tilts.any fun (i,j,l,c) => decide (x = i ∧ y = j ∧ z = l) &&
    tiltCheck g h.plan h.delta h.eta x y z c

def Hybrid.all (h : Hybrid) (g : Groups) : Bool :=
  (types g).all fun x => (types g).all fun y =>
    if x < y ∨ (x = y ∧ x ≠ 0 ∧ freq g x < 2) then true
    else h.entry g x y (x+y) && h.entry g x y (x-y)

def Hybrid.check (h : Hybrid) (g : Groups) (a b : ShiftSpec) : Bool :=
  let A := aggregate g
  lightGuard g h.plan && h.mix.check g &&
    finiteBand g h.plan ⟨h.delta,h.eta,0,0,0,0⟩ && inverseCheck g h.mix h.plan a b &&
    decide (a.cap = false ∧ a.z = 1250000 ∧ b.z = 3600000) &&
    Finite.fitGuard A a h.pair h.many && Finite.fitGuard A b h.pair h.many && h.all g

variable {h : Hybrid}

private lemma hybrid_pair (hw : Matches w g) (hl : lightGuard g h.plan = true)
    (hd : Band (block w) (h.delta/(h.plan.t:ℝ)) (h.eta/(h.plan.t:ℝ)))
    (hc : h.all g = true) (hv : Low (block w) v (h.plan.y / (h.plan.t:ℝ)))
    (hb : IsPair b) (hh : 1.115 < dot v b) : False := by
  obtain ⟨q,ho⟩ := ordered_data hb w
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ (hw.type_mem q.i)) _ (hw.type_mem q.j)
  rw [ite_eq_right (fun h => h.elim ho.not_gt
    (fun e => (hw.freq_two q.ne e.1 e.2.1).not_gt e.2.2))] at ht
  have he : h.entry g (w q.i) (w q.j) (q.combined w) = true := by
    unfold PairData.combined
    split
    · exact (Bool.and_eq_true_iff.mp ht).2
    · exact (Bool.and_eq_true_iff.mp ht).1
  obtain ⟨⟨i,j,l,c⟩,_,hc'⟩ := List.any_eq_true.mp he
  exact tilt_elim hw hl hd hv hb hh q ho (c := c) (Bool.and_eq_true_iff.mp hc').2

set_option maxHeartbeats 1000000 in
theorem checked_hybrid {a b : ShiftSpec} (hw : Matches (fun i => (k i).natAbs) g)
    (ha : TableEntry a) (hb : TableEntry b) (hc : h.check g a b = true) :
    Stable k 0.70 := by
  simp only [Hybrid.check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hl,hm⟩,hd⟩,hi⟩,he⟩,hf⟩,hf'⟩,hall⟩ := hc
  apply reflect_stable
  by_contra hn
  have hp := light_valid hw hl
  obtain ⟨v,hv,hy⟩ := mixed_low hw hm hp hn
  by_cases hN : Narrow v
  · obtain ⟨hcap,hz,hz'⟩ := of_decide_eq_true he
    have he' := even_block (hw.total.trans (of_decide_eq_true hl).1)
    have hr := original_rep hw
    apply mixed_inverse hw hm hl hi hy
    · rw [show (1.25:ℝ) = micro a.z by norm_num [micro,hz]]
      exact (Finite.fit_valid hr hf).2.shift ha he' hp.pos v hv.perp hv.unit (by simp [hcap])
    · rw [show (3.6:ℝ) = micro b.z by norm_num [micro,hz']]
      exact (Finite.fit_valid hr hf').2.shift hb he' hp.pos v hv.perp hv.unit (fun _ => hN)
  unfold Narrow at hN
  push Not at hN
  obtain ⟨u,hu,hu'⟩ := hN
  exact hybrid_pair hw hl (finite_band (a := ⟨h.delta,h.eta,0,0,0,0⟩) hw hl hd) hall hv hu hu'

end Halfspace.Two.Test
