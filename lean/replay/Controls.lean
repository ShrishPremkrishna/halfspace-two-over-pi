import Half.ListTwo
import Half.TwoFinal
import Half.Box300_250Rows
import Half.ListBatch
import Half.TreeReady
import Half.Final

/-! Positive and negative controls. Check the negations directly, so a syntax,
import, heartbeat or resource failure never counts as a successful control. -/

namespace Halfspace.Two
open Real

-- Test the interface between the two independent block developments.
example : Test.RowsStable contacts2 :=
  Test.twos_of_input (fun hd he hr => (Table.maximum_two hd he hr).1)

-- A row delegated to another proof still needs a certificate in this batch.
example : Test.batchCheck (contacts3_000.take 2) [.other, .other] = true := by decide +kernel
example : Test.batchCheck ((contacts3_000.take 2).drop 1) [.other, .other] = false := by decide +kernel

namespace Sel.Middle.Certificates.B300_250
open Join
-- Zero the first potential while keeping its start and all of the prices.
example : boundary a 379812 r0 = true := by decide +kernel
example : boundary a 379812
    (cached a 0 100000 {p0 with values := p0.values.set 0 0} gs0 e0 s0) = false := by
  decide +kernel
end Sel.Middle.Certificates.B300_250

namespace Trees
-- A two-coordinate flat. Change its block leaf to an empty block.
example : verifyWith false (rule weights table) 1 [(70710,70711),(70710,70711)]
    70711 2049 = true := by decide +kernel
example : verifyWith false (rule weights table) 1 [(70710,70711),(70710,70711)]
    70711 1 = false := by decide +kernel
end Trees

-- The stronger decimal is genuinely false. For majority of 1001 bits,
-- every first coefficient is the chance that the other 1000 bits tie.
set_option maxRecDepth 8192 in
example : 1000 * 1001 * (Nat.choose 1000 500)^2 < 637 * 2^2000 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

end Halfspace.Two
