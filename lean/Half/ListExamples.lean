import Half.ListRoutes
import Half.ListTables

/-! Examples of the finite routes with exact integers. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private def exampleRoutes : List ExtraCert :=
  [.mix ⟨⟨1,1000000000,-333333333,4000000000,5,0⟩,0,[]⟩,
   .mix ⟨⟨4,1000000000,247855996,411708574572673832300000000,10940314191913309750614569,388818299⟩,1733000000,[(3, 5, 1893)]⟩,
   .light ⟨⟨100000000,99768729,15978959674,5169180,70200033⟩,⟨231271,6032357,45831300,9852500,137021896,29141938⟩,3,3,⟨⟨5057008,4470395,14734,992623,1018578⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift34,listShift34_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
   .pair ⟨3,3,1,0,[(2,6)],1000000000,30000000000,10000000000,1,1069044968,1055289707,1733000000,501778838,[(3,3,1417)]⟩]

theorem exampleRows (h₂ : RowsStable contacts2) :
    RowsStable [⟨3,0,1,0,0,700⟩, ⟨60,1,0,1,0,700⟩, ⟨151,0,1,0,0,700⟩, ⟨0,6,2,0,0,700⟩] :=
  extra_sound (cs := exampleRoutes) h₂ (by decide +kernel) rows_nil

end Halfspace.Two.Test
