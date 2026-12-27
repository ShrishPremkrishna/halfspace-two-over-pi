import Half.SelEdgeFit
import Half.BoxSound

/-! # A successful packed check proves selection throughout the box -/

namespace Halfspace.Two.Sel.Middle
noncomputable section
variable {p : Param} {rows : List Row} {C : ℕ} {r : Row}
  {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {H β : ℝ} {d : BoxData}

lemma row_fit (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hr : r ∈ rows) (h : ScalarRow p C r) (ho : Occupies p a β k r) :
    Path.RowFit (asTable p rows C) a 2.8 β (1/(2*H)) 1.06 k r (r.l/A) := by
  have hp := apos
  have he : (asTable p rows C).start r = r.start := row_start_eq p hr
  refine ⟨by positivity,ho.lower,?_,ho.stop,?_,?_⟩
  · rw [he]; exact ho.start
  · rw [he]
    exact unrestricted_price ha hd ho true h.lo ho.start
  · intro t ht hc
    exact unrestricted_price ha hd ho false (start_lo hr h ht) hc

theorem fits (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hn : ¬ Contact upperContacts a) (hc : Covers p rows)
    (hrows : ∀ r ∈ rows, ScalarRow p C r)
    (hedges : ∀ r ∈ rows, ∀ s ∈ rows, ScalarMasses p r s 4 2) :
    ∃ v, Path.Fits (asTable p rows C) a 2.8 β (1/(2*H)) 1.06 v := by
  obtain ⟨f,hf⟩ := rows_for_hits ha hd hn hc hrows
  have hrow (j) (hj : Path.Hit a 2.8 β (1/(2*H)) 1.06 j) :=
    hf j (active_of_hit ha hd.beta_hi hj)
  have hpair (j l) (hj : Path.Hit a 2.8 β (1/(2*H)) 1.06 j)
      (hl : Path.Hit a 2.8 β (1/(2*H)) 1.06 l) :=
    pair_exists ha hd (active_of_hit ha hd.beta_hi hj) (active_of_hit ha hd.beta_hi hl)
      (hrow j hj).2 (hrow l hl).2
  refine ⟨⟨f,fun r => r.l/A⟩,?_,?_,?_⟩
  · intro j hj
    obtain ⟨hr,ho⟩ := hrow j hj
    exact row_fit ha hd hr (hrows _ hr) ho
  · intro j l hj hl _ hlt
    obtain ⟨_,e⟩ := hpair j l hj hl hlt
    have hr := (hrow j hj).1
    have hs := (hrow l hl).1
    exact e.edge_fit hr hs (hrows _ hr) (hrows _ hs) (hedges _ hr _ hs)
  · intro j l hj hl hlt hm hs
    obtain ⟨_,e⟩ := hpair j l hj hl hlt
    have h := hrows _ (hrow j hj).1
    change Path.Beyond ((projection p 2:ℝ)/A) (min 5 (f j).waitN) _
    rw [guard_steps h,h.delay_eq]
    exact e.guarded hs hm

theorem scalar_certified (ha : Path.Normalized a H β) (hi : InBox d H β) (hs : ScalarBox d) :
    Path.Certified upperContacts a β := by
  obtain ⟨hd,rows,C,hb,hc,hrows,hedges⟩ := hs
  have hu := bounds_of_valid hd hi
  have hh := ha.positive.trans_le ha.bounds.2
  exact ⟨Row,asTable (params d) rows C,2.8,1/(2*H),1.06,verified hu hrows,
    by norm_num,by positivity,hu.blo,budget_credit ha hd hi hb,
    fun hn => fits ha hu hn hc hrows hedges⟩

theorem check_certified (ha : Path.Normalized a H β) (hi : InBox d H β) (hc : check d = true) :
    Path.Certified upperContacts a β :=
  scalar_certified ha hi (check_scalar hc)

theorem check_selects (ha : Path.Normalized a H β) (hi : InBox d H β) (hc : check d = true) :
    Selects upperContacts a :=
  (check_certified ha hi hc).selects ha

end
end Halfspace.Two.Sel.Middle
