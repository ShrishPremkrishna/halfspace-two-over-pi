import Half.ListRoutes
import Half.TestShiftTables

namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private def finiteExample : ExtraCert :=
  .light ⟨⟨100000000,99326240,10390091357,8315875,57429951⟩,⟨673760,9658259,48897300,65179700,124489316,23378422⟩,6,6,⟨⟨3381883,2333499,60345,936486,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow3,shiftRow3_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩

theorem finiteLightExample (h₂ : RowsStable contacts2) :
    RowsStable [⟨59,9,1,0,0,700⟩, ⟨0,8,0,1,0,700⟩, ⟨0,0,2,0,0,600⟩] :=
  extra_sound (cs := [finiteExample,.half 8,.threes]) h₂ (by decide +kernel) rows_nil

end Halfspace.Two.Test
