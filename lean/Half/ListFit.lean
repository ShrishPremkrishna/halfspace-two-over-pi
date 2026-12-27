import Half.TestLightInt

/-! # Shift tables on shorter blocks

The retained subset argument of TestFitInt needs only an endpoint at
least seven. This holds down to mass 20. All pricing, moment and tail
inequalities are unchanged. -/
namespace Halfspace.Two.Test.Finite
open Real Finset
variable {n : ℕ} {k l : Fin n → ℤ} {w : Fin n → ℕ} {G : Groups}
  {A : Aggregate} {s : ShiftSpec} {m : MassPlan} {b : Fin n → ℝ}

def retainGuard (A : Aggregate) (W : ℤ) : Bool :=
  decide (20 ≤ secondSum A ∧ W^2*secondSum A ≤ 1000000000000*onesSum A)

lemma retain_valid (h : Represents A k) {W : ℤ} (hc : retainGuard A W = true) :
    0 < mass k ∧ 7 ≤ endpointX k ∧
    Nonempty (Retained (unitBlock k) (micro W) (endpointX k)) := by
  obtain ⟨hd,hw⟩ := of_decide_eq_true hc
  have hd' : 20 ≤ (secondSum A:ℝ) := by exact_mod_cast hd
  have hw' : (W:ℝ)^2*secondSum A ≤ 1000000000000*onesSum A := by exact_mod_cast hw
  rw [h.squares] at hd' hw'
  rw [h.ones] at hw'
  have hp : 0 < mass k := by linarith
  let S := univ.filter fun i => (k i).natAbs = 1
  have he (i) (hi : i ∈ S) : |unitBlock k i| = 1/√(mass k) := by
    have ha := (mem_filter.mp hi).2
    rw [unit_abs,show |vec k i| = 1 by simpa [vec] using
      (show ((k i).natAbs:ℝ) = 1 by exact_mod_cast ha)]
  refine ⟨hp,?_,⟨S,?_,?_⟩⟩
  · have hs : 4.46 ≤ √(mass k) := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
    unfold endpointX
    nlinarith only [hs,pi_gt_d6]
  · have hf (i) (hi : i ∈ S) : unitBlock k i ^ 2 = 1/mass k := by
      rw [← sq_abs,he i hi,div_pow,sq_sqrt hp.le,one_pow]
    rw [sum_congr rfl hf,sum_const,nsmul_eq_mul]
    unfold micro S
    field_simp
    linarith only [hw']
  · intro i hi
    rw [he i hi,endpointX]
    field_simp
    exact le_rfl

def fitGuard (A : Aggregate) (s : ShiftSpec) (m v : ℤ) : Bool :=
  retainGuard A s.W && priceGuard A 2 s.H m &&
    (decide (s.H ≤ s.V) || priceGuard A 4 s.V v)

lemma fit_valid (h : Represents A k) {m v : ℤ} (hc : fitGuard A s m v = true) :
    0 < mass k ∧ Fits k s := by
  simp only [fitGuard,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hr,hp⟩,hv⟩ := hc
  obtain ⟨hd,hx,hw⟩ := retain_valid h hr
  have hh : PriceCap (unitBlock k) 2 (micro s.H) := by simpa using price_valid h hd hp
  refine ⟨hd,hx,hw,hh,?_⟩
  rcases hv with hv|hv
  · exact hh.mono (by norm_num) (by unfold micro; gcongr) (by norm_num)
  simpa using price_valid h hd hv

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

end Halfspace.Two.Test.Finite
