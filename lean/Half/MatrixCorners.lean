import Half.MatrixSigns

/-! # Coefficient signs in the six quadrants, checked in the kernel -/
namespace Halfspace.Two.Form

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem c51 : corner 5 12 0 1 = true := by decide +kernel
theorem c52 : corner 5 12 5 2 = true := by decide +kernel
theorem c71 : corner 7 10 0 1 = true := by decide +kernel
theorem c72 : corner 7 10 5 2 = true := by decide +kernel
theorem c101 : corner 10 8 0 1 = true := by decide +kernel
theorem c102 : corner 10 8 5 2 = true := by decide +kernel
theorem c121 : corner 12 6 0 1 = true := by decide +kernel
theorem c122 : corner 12 6 5 2 = true := by decide +kernel
theorem c161 : corner 16 5 0 1 = true := by decide +kernel
theorem c162 : corner 16 5 5 2 = true := by decide +kernel
theorem c301 : corner 30 4 0 1 = true := by decide +kernel
theorem c302 : corner 30 4 5 2 = true := by decide +kernel

end Halfspace.Two.Form
