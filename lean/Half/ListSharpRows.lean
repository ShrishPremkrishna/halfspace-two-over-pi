import Half.ListSharpCheck
import Half.ListSeparateInt
import Half.ListInverse

/-! # Pairwise signed tilts and the two inverse tests -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {k : Fin n → ℤ} {v : Fin n → ℝ}

structure SharpRow where
  plan : LightPlan
  mix : Mix
  pair : ℤ
  many : ℤ
  tilts : List (ℕ × ℕ × ℤ × SharpCert)

def SharpRow.entry (h : SharpRow) (g : Groups) (r t : ℤ) (x y : ℕ) (s : ℤ) : Bool :=
  h.tilts.any fun (i,j,l,c) => decide (x = i ∧ y = j ∧ s = l) &&
    sharpCheck g h.plan r t x y s c

def SharpRow.all (h : SharpRow) (g : Groups) (r t : ℤ) : Bool :=
  (types g).all fun x => (types g).all fun y =>
    if x < y ∨ (x = y ∧ x ≠ 0 ∧ freq g x < 2) then true
    else h.entry g r t x y 1 && h.entry g r t x y (-1)

def SharpRow.check (h : SharpRow) (g : Groups) (a b : ShiftSpec) (r t : ℤ) : Bool :=
  let A := aggregate g
  lightGuard g h.plan && h.mix.check g && inverseCheck g h.mix h.plan a b &&
    decide (42 ≤ energy g ∧ a.cap = false ∧ a.z = 1250000 ∧ b.z = 3600000) &&
    Finite.fitGuard A a h.pair h.many && Finite.fitGuard A b h.pair h.many && h.all g r t

variable {h : SharpRow} {r t : ℤ} {cap : ℝ}

private lemma sharp_pairs (hw : Matches w g) (hl : lightGuard g h.plan = true)
    (hc : h.all g r t = true) (hv : Low (block w) v (h.plan.y / (h.plan.t:ℝ)))
    (ha : Arc r t cap) : ∀ b, IsPair b → dot v b ≤ cap := by
  intro b hb
  by_contra! hh
  obtain ⟨q,ho⟩ := ordered_data hb w
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ (hw.type_mem q.i)) _ (hw.type_mem q.j)
  rw [ite_eq_right (fun h => h.elim ho.not_gt
    (fun e => (hw.freq_two q.ne e.1 e.2.1).not_gt e.2.2))] at ht
  have he : h.entry g r t (w q.i) (w q.j) q.sgnPair = true := by
    have hs : q.sgnPair = 1 ∨ q.sgnPair = -1 := by
      rcases q.left with hi|hi <;> rcases q.right with hj|hj <;>
        norm_num [PairData.sgnPair,hi,hj]
    rcases hs with hs|hs
    · rw [hs]; exact (Bool.and_eq_true_iff.mp ht).1
    · rw [hs]; exact (Bool.and_eq_true_iff.mp ht).2
  obtain ⟨⟨i,j,l,c⟩,_,hc'⟩ := List.any_eq_true.mp he
  exact sharp_elim hw hl hv hb hh ha q ho (c := c) (Bool.and_eq_true_iff.mp hc').2

private lemma broad_arc : Arc 788424 615132 1.115 := by
  refine ⟨by norm_num [micro],by norm_num [micro,rightEnd],?_,?_⟩
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by norm_num [micro])]
    norm_num [micro]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num [micro]

private lemma tight_arc : Arc 735300 677741 1.04 := by
  refine ⟨by norm_num [micro],by norm_num [micro,rightEnd],?_,?_⟩
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by norm_num [micro])]
    norm_num [micro]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num [micro]

set_option maxHeartbeats 1000000 in
theorem checked_broad {a b : ShiftSpec} (hw : Matches (fun i => (k i).natAbs) g)
    (ha : TableEntry a) (hb : TableEntry b) (hc : h.check g a b 788424 615132 = true) :
    Stable k 0.70 := by
  simp only [SharpRow.check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hl,hm⟩,hi⟩,he⟩,hf⟩,hf'⟩,hall⟩ := hc
  apply reflect_stable
  by_contra hn
  have hp := light_valid hw hl
  obtain ⟨v,hv,hy⟩ := mixed_low hw hm hp hn
  obtain ⟨_,hcap,hz,hz'⟩ := of_decide_eq_true he
  have he' := even_block (hw.total.trans (of_decide_eq_true hl).1)
  have hr := original_rep hw
  apply mixed_inverse hw hm hl hi hy
  · rw [show (1.25:ℝ) = micro a.z by norm_num [micro,hz]]
    exact (Finite.fit_valid hr hf).2.shift ha he' hp.pos v hv.perp hv.unit (by simp [hcap])
  · rw [show (3.6:ℝ) = micro b.z by norm_num [micro,hz']]
    exact (Finite.fit_valid hr hf').2.shift hb he' hp.pos v hv.perp hv.unit
      (fun _ => sharp_pairs hw hl hall hv broad_arc)

set_option maxHeartbeats 1000000 in
theorem checked_tight {a b : ShiftSpec} (hw : Matches (fun i => (k i).natAbs) g)
    (ha : Separated.TableEntry a) (hb : Separated.TableEntry b)
    (hc : h.check g a b 735300 677741 = true) : Stable k 0.70 := by
  simp only [SharpRow.check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hl,hm⟩,hi⟩,he⟩,hf⟩,hf'⟩,hall⟩ := hc
  apply reflect_stable
  by_contra hn
  have hp := light_valid hw hl
  obtain ⟨v,hv,hy⟩ := mixed_low hw hm hp hn
  obtain ⟨hd,hcap,hz,hz'⟩ := of_decide_eq_true he
  have he' := even_block (hw.total.trans (of_decide_eq_true hl).1)
  have hr := original_rep hw
  have hx : 10 ≤ endpointX (block fun i => (k i).natAbs) := by
    have hm' : 42 ≤ mass (block fun i => (k i).natAbs) := by rw [hw.energy_eq]; exact_mod_cast hd
    have hs : 6.4 ≤ √(mass (block fun i => (k i).natAbs)) :=
      (le_sqrt (by norm_num) hp.pos.le).mpr (by linarith)
    unfold endpointX
    nlinarith only [hs,pi_gt_d6]
  apply mixed_inverse hw hm hl hi hy
  · rw [show (1.25:ℝ) = micro a.z by norm_num [micro,hz]]
    exact Separated.shift (Finite.fit_valid hr hf).2 ha hx he' hp.pos v hv.perp hv.unit
      (by simp [hcap])
  · rw [show (3.6:ℝ) = micro b.z by norm_num [micro,hz']]
    exact Separated.shift (Finite.fit_valid hr hf').2 hb hx he' hp.pos v hv.perp hv.unit
      (fun _ => sharp_pairs hw hl hall hv tight_arc)

end Halfspace.Two.Test
