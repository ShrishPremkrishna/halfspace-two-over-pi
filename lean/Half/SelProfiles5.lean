import Half.SelProfiles

/-! # Kernel comparisons indexed by the multiplicities of 3, 4 and 5 -/

namespace Halfspace.Two.Sel.Middle
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem check_0_0_1 : actual 0 0 1 = expected 0 0 1 := by decide +kernel
theorem check_1_0_1 : actual 1 0 1 = expected 1 0 1 := by decide +kernel
theorem check_2_0_1 : actual 2 0 1 = expected 2 0 1 := by decide +kernel
theorem check_3_0_1 : actual 3 0 1 = expected 3 0 1 := by decide +kernel
theorem check_4_0_1 : actual 4 0 1 = expected 4 0 1 := by decide +kernel
theorem check_5_0_1 : actual 5 0 1 = expected 5 0 1 := by decide +kernel
theorem check_6_0_1 : actual 6 0 1 = expected 6 0 1 := by decide +kernel
theorem check_7_0_1 : actual 7 0 1 = expected 7 0 1 := by decide +kernel
theorem check_0_1_1 : actual 0 1 1 = expected 0 1 1 := by decide +kernel
theorem check_1_1_1 : actual 1 1 1 = expected 1 1 1 := by decide +kernel
theorem check_2_1_1 : actual 2 1 1 = expected 2 1 1 := by decide +kernel
theorem check_3_1_1 : actual 3 1 1 = expected 3 1 1 := by decide +kernel
theorem check_0_2_1 : actual 0 2 1 = expected 0 2 1 := by decide +kernel

end Halfspace.Two.Sel.Middle
