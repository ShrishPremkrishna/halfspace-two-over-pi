import Half.SelProjectedEdge

/-! # Real edge witnesses from scalar transitions -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {p : Param} {rows : List Row} {n : ℕ} {a : Fin n → ℝ} {k j : Fin n → ℤ}
  {H β : ℝ} {r s : Row} {M y X C : ℕ}

lemma start_lo (hr : r ∈ rows) (h : ScalarRow p C r) {t : ℕ}
    (ht : (asTable p rows C).start r ≤ t) : 140 ≤ t := by
  change rowStart p rows r ≤ t at ht
  rw [row_start_eq p hr] at ht
  exact h.lo.trans ht

namespace Pair
variable (e : Pair p a H β k j r s M)
include e

lemma far_fit (hr : r ∈ rows) (hs : s ∈ rows)
    (h : ScalarRow p C r) (h' : ScalarRow p C s)
    {shift : ℕ} (hb : spacing*shift ≤ β*(score a j-score a k))
    (he : ScalarEdge p r s shift 5 0 4 (unrestricted p false r) (unrestricted p true s)) :
    ∃ w, Path.EdgeFit (asTable p rows C) a 2.8 β (1/(2*H)) 1.06 k j r s (r.l/A) (s.l/A) w := by
  refine ⟨realEdge p s shift 5 0 4 (unrestricted p false r) (unrestricted p true s),
    ⟨hr,hs,shift,5,0,4,_,_,by decide,le_rfl,he,rfl⟩,hb,Or.inl rfl,
    Or.inl rfl,Or.inl rfl,?_,?_⟩
  · intro t ht hc
    exact unrestricted_price e.norm e.bounds e.row false (start_lo hr h ht) hc
  · intro t ht hc
    exact unrestricted_price e.norm e.bounds e.next true (start_lo hs h' ht) hc

lemma short_fit (hr : r ∈ rows) (hs : s ∈ rows)
    (h : ScalarRow p C r) (h' : ScalarRow p C s)
    (hm : M = 2 ∨ M = 4 ∨ M = 6) (hy : (y:ℝ)/A ≤ score a j-score a k)
    (hX : score a j-score a k ≤ (X:ℝ)/A)
    (hc : Compatible r s M X (frontQ a k j M) (frontQ a j k M)) (he : ShortEdge p r s M y X) :
    ∃ w, Path.EdgeFit (asTable p rows C) a 2.8 β (1/(2*H)) 1.06 k j r s (r.l/A) (s.l/A) w := by
  refine ⟨realEdge p s (shortShift p M y) (advances p X) (needed r s M y X) (allowed r s M y X)
    (sidePrice p false r s M y X) (sidePrice p true s r M y X),
    ⟨hr,hs,shortShift p M y,advances p X,needed r s M y X,allowed r s M y X,
      sidePrice p false r s M y X,sidePrice p true s r M y X,min_le_left _ _,min_le_left _ _,he,rfl⟩,
    e.near_shift hy,rounded_span (proj_two_pos e.bounds) hX,?_,?_,?_,?_⟩
  · refine Or.inr ⟨(fee r s M y X:ℝ)/A,(label_out _).ge,?_⟩
    intro z hz
    exact (e.front (h.radius.1.trans_le h.radius.2) hz).charge_bound hc.front hy hX
  · refine Or.inr ⟨(fee s r M y X:ℝ)/A,(label_mark _).le,?_⟩
    intro z hz
    have hu := (e.back (h'.radius.1.trans_le h'.radius.2) hz).charge_bound hc.back hy hX
    rw [mul_neg,← sub_eq_add_neg,neg_sq] at hu
    exact hu
  · intro t ht hb
    exact half_price e.norm e.bounds e.row.lower hm (e.outgoing hy hc) (start_lo hr h ht) hb
  · intro t ht hb
    exact half_price e.norm e.bounds e.next.lower hm (e.incoming hy hc) (start_lo hs h' ht) hb

theorem edge_fit (hr : r ∈ rows) (hs : s ∈ rows)
    (h : ScalarRow p C r) (h' : ScalarRow p C s) (hm : ScalarMasses p r s 4 2) :
    ∃ w, Path.EdgeFit (asTable p rows C) a 2.8 β (1/(2*H)) 1.06 k j r s (r.l/A) (s.l/A) w := by
  have h₀ := e.mass_pos
  have h₁ := e.even
  rcases e.transition h h' hm (by omega) (by decide) (by decide) (by decide) with
    ⟨_,hb,he⟩|⟨hM,_,_,hy,hX,hc,he⟩
  · exact e.far_fit hr hs h h' hb he
  exact e.short_fit hr hs h h' hM hy hX hc he

end Pair
end
end Halfspace.Two.Sel.Middle
