import Half.TestMassInt

/-! # Checking all allowed pair cancellations

The support includes zero unconditionally. Equal nonzero magnitudes
require two copies. Sorting the pair and using its sum or absolute
difference avoids repeated work for the two orientations.
-/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {k l : Fin n → ℤ} {w : Fin n → ℕ} {G : Groups}
  {A : Aggregate} {s : ShiftSpec} {m : MassPlan} {b : Fin n → ℝ}

def cancelGuard (m : MassPlan) (s : ShiftSpec) (t c : ℤ) : Bool :=
  tailGuard m s.W && decide (0 < t ∧ 0 ≤ m.r ∧ s.cap = false ∧ 0 < s.z ∧
    1450*m.r*c*s.z ≤ 1000000000*t*(m.p-s.J))

def mergeGuard (A : Aggregate) (d B : ℤ) (m : MassPlan) (s : ShiftSpec)
    (prices : List ℤ) : Bool :=
  momentGuard A m B && decide (1000000000000*secondSum A ≤ m.r^2*d) &&
    retainGuard A s.W && decide (s.H ≤ s.V) && prices.any (priceGuard A 2 s.H)

lemma merge_valid (h : Represents A l) (hk : EvenForm l) {d B t c : ℤ} {prices : List ℤ}
    (hd : (d:ℝ) = mass k) (hs : TableEntry s) (hc : cancelGuard m s t c = true)
    (hg : mergeGuard A d B m s prices = true) : CancelTest k l ((c:ℝ)/t) := by
  simp only [cancelGuard,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨ht,ht',hr,hn,hz,he⟩ := hc
  simp only [mergeGuard,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hg
  obtain ⟨⟨⟨⟨ha,hb⟩,hw⟩,hv⟩,q,_,hq⟩ := hg
  obtain ⟨hl,hf⟩ := fit_valid (m := q) (v := 0) h (s := s)
    (by simp [fitGuard,hw,hq,hv])
  have hb' : 1000000000000*(secondSum A:ℝ) ≤ (m.r:ℝ)^2*d := by exact_mod_cast hb
  rw [h.squares,hd] at hb'
  refine cancel_of_entry (r := micro m.r) hs hk hl hf (moment_valid h hl hf.stop ht ha)
    (tail_valid ht).2.2.2.1 (by unfold micro; positivity) hn (by unfold micro; positivity) ?_ ?_
  · unfold micro
    linarith only [hb']
  have he' : 1450*(m.r:ℝ)*c*s.z ≤ 1000000000*(t:ℝ)*(m.p-s.J) := by exact_mod_cast he
  unfold micro
  field_simp
  linarith only [he']

structure MergePlan where
  mass : MassPlan
  top : ℤ
  prices : List ℤ

def updateGuard (G : Groups) (p : MergePlan) (s : ShiftSpec) (x y z : ℕ) : Bool :=
  let B := max p.top (z:ℤ)
  mergeGuard (adjust (aggregate G) x y z) (energy G) B p.mass s
    ((3*(z:ℤ)) :: p.prices.map (max B))

def allMerges (G : Groups) (p : MergePlan) (s : ShiftSpec) : Bool :=
  (types G).all fun x => (types G).all fun y =>
    if y < x ∨ (x = y ∧ x ≠ 0 ∧ freq G x < 2) then true
    else updateGuard G p s x y (x+y) && updateGuard G p s x y (y-x)

lemma ordered_merge {p : MergePlan} (hw : Matches w G) (hg : allMerges G p s = true)
    {i j : Fin n} (hne : i ≠ j) (hij : w i ≤ w j) {z : ℕ}
    (hz : z = w i + w j ∨ z = w j - w i) : updateGuard G p s (w i) (w j) z = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hg _ (hw.type_mem i)) _ (hw.type_mem j)
  rw [ite_eq_right (fun h => h.elim hij.not_gt
    (fun e => (hw.freq_two hne e.1 e.2.1).not_gt e.2.2))] at h
  rcases hz with rfl|rfl
  · exact (Bool.and_eq_true_iff.mp h).1
  exact (Bool.and_eq_true_iff.mp h).2

lemma all_cancel {p : MergePlan} {t c : ℤ} (hw : Matches w G) (hk : EvenForm (block w))
    (hs : TableEntry s) (hc : cancelGuard p.mass s t c = true)
    (hg : allMerges G p s = true) (q : PairData b) :
    CancelTest (block w) (q.merge (block w)) ((c:ℝ)/t) := by
  have he := merge_rep hw q
  let z := (q.merge (block w) q.i).natAbs
  have hz : z = w q.i + w q.j ∨ (z = w q.i - w q.j ∧ w q.j ≤ w q.i) ∨
      (z = w q.j - w q.i ∧ w q.i ≤ w q.j) := by
    unfold z
    rcases q.left with hs'|hs' <;> rcases q.right with ht|ht <;>
      simp [PairData.merge,q.ne,block,hs',ht] <;> omega
  rcases le_total (w q.i) (w q.j) with hij|hij
  · exact merge_valid he (q.even hk) hw.energy_eq.symm hs hc
      (ordered_merge hw hg q.ne hij (z := z) (by omega))
  have ee : adjust (aggregate G) (w q.i) (w q.j) z = adjust (aggregate G) (w q.j) (w q.i) z := by
    funext f
    unfold adjust
    ring
  rw [ee] at he
  exact merge_valid he (q.even hk) hw.energy_eq.symm hs hc
    (ordered_merge hw hg q.ne.symm hij (z := z) (by omega))

end Halfspace.Two.Test
