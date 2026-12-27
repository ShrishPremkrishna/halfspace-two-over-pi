import Half.EventSmall
import Half.EventOrder
import Half.ListPlan

/-! # The 29 small exceptional rows of the maximum-three list -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem eventRows : RowsStable listPending :=
  rows_cons (Event.row Event.check_1_1_1) <|
  rows_cons (Event.row Event.check_3_1_1) <|
  rows_cons (Event.row Event.check_1_3_1) <|
  rows_cons (Event.row Event.check_4_0_2) <|
  rows_cons (Event.row Event.check_0_2_2) <|
  rows_cons (Event.row Event.check_2_2_2) <|
  rows_cons (Event.row Event.check_0_4_2) <|
  rows_cons (Event.row Event.check_3_1_3) <|
  rows_cons (Event.row Event.check_2_4_2) <|
  rows_cons (Event.row Event.check_1_3_3) <|
  rows_cons (Event.row Event.check_2_2_4) <|
  rows_cons (Event.row Event.check_1_5_3) <|
  rows_cons (Event.row Event.check_0_4_4) <|
  rows_cons (Event.row Event.check_1_7_3) <|
  rows_cons (Event.row Event.check_1_3_5) <|
  rows_cons (Event.row Event.check_0_6_4) <|
  rows_cons (Event.row Event.check_1_9_3) <|
  rows_cons (Event.row Event.check_1_5_5) <|
  rows_cons (Event.row Event.check_0_8_4) <|
  rows_cons (Event.row Event.check_0_4_6) <|
  rows_cons (Event.row Event.check_0_10_4) <|
  rows_cons (Event.row Event.check_0_6_6) <|
  rows_cons (Event.row Event.check_0_12_4) <|
  rows_cons (Event.row Event.check_0_8_6) <|
  rows_cons (Event.row Event.check_0_14_4) <|
  rows_cons (Event.row Event.check_0_6_8) <|
  rows_cons (Event.row Event.check_0_16_4) <|
  rows_cons (Event.row Event.check_0_18_4) <|
  rows_cons (Event.row Event.check_0_6_10) <|
  rows_nil

end Halfspace.Two.Test
