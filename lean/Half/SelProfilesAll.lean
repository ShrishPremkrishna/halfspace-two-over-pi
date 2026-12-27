import Half.SelProfiles3
import Half.SelProfiles4
import Half.SelProfiles5

/-! # Coverage of every short nonflat profile -/

namespace Halfspace.Two.Sel.Middle

lemma profiles_all {c d e : ℕ} (h : 72*c+240*d+600*e ≤ 1120) :
    actual c d e = expected c d e := by
  have he : e ≤ 1 := by omega
  interval_cases e
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · have hc : c ≤ 15 := by omega
      interval_cases c
      · exact check_0_0_0
      · exact check_1_0_0
      · exact check_2_0_0
      · exact check_3_0_0
      · exact check_4_0_0
      · exact check_5_0_0
      · exact check_6_0_0
      · exact check_7_0_0
      · exact check_8_0_0
      · exact check_9_0_0
      · exact check_10_0_0
      · exact check_11_0_0
      · exact check_12_0_0
      · exact check_13_0_0
      · exact check_14_0_0
      · exact check_15_0_0
    · have hc : c ≤ 12 := by omega
      interval_cases c
      · exact check_0_1_0
      · exact check_1_1_0
      · exact check_2_1_0
      · exact check_3_1_0
      · exact check_4_1_0
      · exact check_5_1_0
      · exact check_6_1_0
      · exact check_7_1_0
      · exact check_8_1_0
      · exact check_9_1_0
      · exact check_10_1_0
      · exact check_11_1_0
      · exact check_12_1_0
    · have hc : c ≤ 8 := by omega
      interval_cases c
      · exact check_0_2_0
      · exact check_1_2_0
      · exact check_2_2_0
      · exact check_3_2_0
      · exact check_4_2_0
      · exact check_5_2_0
      · exact check_6_2_0
      · exact check_7_2_0
      · exact check_8_2_0
    · have hc : c ≤ 5 := by omega
      interval_cases c
      · exact check_0_3_0
      · exact check_1_3_0
      · exact check_2_3_0
      · exact check_3_3_0
      · exact check_4_3_0
      · exact check_5_3_0
    · have hc : c ≤ 2 := by omega
      interval_cases c
      · exact check_0_4_0
      · exact check_1_4_0
      · exact check_2_4_0
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · have hc : c ≤ 7 := by omega
      interval_cases c
      · exact check_0_0_1
      · exact check_1_0_1
      · exact check_2_0_1
      · exact check_3_0_1
      · exact check_4_0_1
      · exact check_5_0_1
      · exact check_6_0_1
      · exact check_7_0_1
    · have hc : c ≤ 3 := by omega
      interval_cases c
      · exact check_0_1_1
      · exact check_1_1_1
      · exact check_2_1_1
      · exact check_3_1_1
    · have hc : c ≤ 0 := by omega
      interval_cases c
      · exact check_0_2_1

end Halfspace.Two.Sel.Middle
