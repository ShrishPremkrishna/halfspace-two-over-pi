import Half.BoxRow

/-! # Soundness of the packed arithmetic for the middle band -/
namespace Halfspace.Two.Sel.Middle

open Packed

theorem check_scalar {d : BoxData} (h : check d = true) : ScalarBox d := by
  let a := params d
  let rows := buildRows a (basis a true) (basis a false) radCuts d.pots
  let ceiling := initialBound rows
  change (validBox d && (rows.all (boundary a ceiling) && budgets d ceiling &&
    rows.all (sourceOK a lines (basis a true) (basis a false) rows))) = true at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have ha := domain_params h.1
  obtain ⟨hs, hr⟩ := built_rows ha radCuts cut_radii d.pots h.2.1.1
  refine ⟨h.1, rows, ceiling, h.2.1.2, hs, ?_, ?_⟩
  · exact fun r hrow => scalar_row (hr r hrow) (h.2.1.1 r hrow)
  · intro r hrow s hdest
    have he := h.2.2 r hrow
    rw [sourceOK, List.all_eq_true] at he
    exact scalar_masses ha (hr r hrow) (hr s hdest) (he s hdest)

end Halfspace.Two.Sel.Middle
