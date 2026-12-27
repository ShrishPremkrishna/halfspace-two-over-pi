import Half.EventSum

/-! # Exact certificates for the small residual profiles -/
namespace Halfspace.Two.Event
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem check_1_1_1 : Plan.check ⟨1,1,-1,1/4,1,42817/100000,43/50,0⟩ 1 1 1 = true := by decide +kernel
theorem check_3_1_1 : Plan.check ⟨1/3,1,-1,1/4,1,7297/20000,53/50,0⟩ 3 1 1 = true := by decide +kernel
theorem check_1_3_1 : Plan.check ⟨1,1/3,-1,1/4,1/3,48683/100000,53/50,0⟩ 1 3 1 = true := by decide +kernel
theorem check_4_0_2 : Plan.check ⟨0,0,0,4/9,0,33333/50000,34/25,0⟩ 4 0 2 = true := by decide +kernel
theorem check_0_2_2 : Plan.check ⟨0,0,0,1/2,0,7071/10000,117/100,0⟩ 0 2 2 = true := by decide +kernel
theorem check_2_2_2 : Plan.check ⟨0,0,0,1/2,0,7071/10000,99/100,0⟩ 2 2 2 = true := by decide +kernel
theorem check_0_4_2 : Plan.check ⟨0,0,0,4/9,0,33333/50000,34/25,0⟩ 0 4 2 = true := by decide +kernel
theorem check_3_1_3 : Plan.check ⟨1/3,1,-1/3,1/4,1/3,2941/6250,51/50,0⟩ 3 1 3 = true := by decide +kernel
theorem check_2_4_2 : Plan.check ⟨0,0,0,4/9,0,33333/50000,89/100,73/100⟩ 2 4 2 = true := by decide +kernel
theorem check_1_3_3 : Plan.check ⟨1,1/3,-1/3,1/4,1/9,49681/100000,51/50,0⟩ 1 3 3 = true := by decide +kernel
theorem check_2_2_4 : Plan.check ⟨0,0,0,4/9,0,33333/50000,99/100,0⟩ 2 2 4 = true := by decide +kernel
theorem check_1_5_3 : Plan.check ⟨1,1/5,-1/3,1/4,2/15,9887/20000,9/10,0⟩ 1 5 3 = true := by decide +kernel
theorem check_0_4_4 : Plan.check ⟨0,0,0,4/9,0,33333/50000,113/100,0⟩ 0 4 4 = true := by decide +kernel
theorem check_1_7_3 : Plan.check ⟨1,1/7,-1/3,1/4,1/7,24643/50000,17/20,0⟩ 1 7 3 = true := by decide +kernel
theorem check_1_3_5 : Plan.check ⟨1,1/3,-1/5,1/4,1/15,49859/100000,101/100,0⟩ 1 3 5 = true := by decide +kernel
theorem check_0_6_4 : Plan.check ⟨0,0,0,9/25,0,3/5,19/20,0⟩ 0 6 4 = true := by decide +kernel
theorem check_1_9_3 : Plan.check ⟨1,1/9,-1/3,1/4,1/7,24623/50000,83/100,0⟩ 1 9 3 = true := by decide +kernel
theorem check_1_5_5 : Plan.check ⟨1,1/5,-1/5,1/4,1/10,49601/100000,22/25,0⟩ 1 5 5 = true := by decide +kernel
theorem check_0_8_4 : Plan.check ⟨0,0,0,16/49,0,28571/50000,89/100,0⟩ 0 8 4 = true := by decide +kernel
theorem check_0_4_6 : Plan.check ⟨0,0,0,9/25,0,3/5,107/100,0⟩ 0 4 6 = true := by decide +kernel
theorem check_0_10_4 : Plan.check ⟨0,0,0,25/81,0,11111/20000,17/20,0⟩ 0 10 4 = true := by decide +kernel
theorem check_0_6_6 : Plan.check ⟨0,0,0,9/25,0,3/5,23/25,0⟩ 0 6 6 = true := by decide +kernel
theorem check_0_12_4 : Plan.check ⟨0,0,0,36/121,0,10909/20000,83/100,0⟩ 0 12 4 = true := by decide +kernel
theorem check_0_8_6 : Plan.check ⟨0,0,0,16/49,0,28571/50000,43/50,0⟩ 0 8 6 = true := by decide +kernel
theorem check_0_14_4 : Plan.check ⟨0,0,0,49/169,0,26923/50000,41/50,0⟩ 0 14 4 = true := by decide +kernel
theorem check_0_6_8 : Plan.check ⟨0,0,0,16/49,0,28571/50000,9/10,0⟩ 0 6 8 = true := by decide +kernel
theorem check_0_16_4 : Plan.check ⟨0,0,0,64/225,0,53333/100000,81/100,0⟩ 0 16 4 = true := by decide +kernel
theorem check_0_18_4 : Plan.check ⟨0,0,0,81/289,0,52941/100000,4/5,0⟩ 0 18 4 = true := by decide +kernel
theorem check_0_6_10 : Plan.check ⟨0,0,0,25/81,0,11111/20000,89/100,0⟩ 0 6 10 = true := by decide +kernel

end Halfspace.Two.Event
