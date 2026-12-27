import Half.TestLightInt
import Half.TestShiftTables

/-! # A light profile with arbitrary padding and coordinate signs -/
namespace Halfspace.Two.Test
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def trialCert : LightCert :=
  ⟨⟨100000000,99779872,16578809636,4976273,70222432⟩,
    ⟨1147919,7638416,45833700,8827500,135855685,29180241⟩,
    ⟨3,54217,8637⟩,3,3,⟨⟨5147589,4550468,13927,993029,1017912⟩,3,[0, 3, 9]⟩⟩

theorem trialStable {n : ℕ} {k : Fin n → ℤ}
    (hw : Matches (fun i => (k i).natAbs) [(1,157),(3,1)]) : Stable k 0.70 :=
  checked_light (c := trialCert) hw shiftRow1_entry shiftRow8_entry shiftRow0_entry
    (by decide +kernel)

end Halfspace.Two.Test
