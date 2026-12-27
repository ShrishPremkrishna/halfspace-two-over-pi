import Half.ListPlan

/-! # Reassemble small kernel checks within a contact chunk -/
namespace Halfspace.Two.Test

theorem routed_append {a b p q : List ContactRow} (ha : Routed a p) (hb : Routed b q) :
    Routed (a ++ b) (p ++ q) := by
  intro ht hp
  exact rows_append (ha ht (fun r hr => hp r (List.mem_append_left _ hr)))
    (hb ht (fun r hr => hp r (List.mem_append_right _ hr)))

end Halfspace.Two.Test
