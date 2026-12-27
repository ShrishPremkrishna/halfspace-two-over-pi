import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert3_089_0 : List RowCert := [
  .direct 1733000000 473021554 81156353 [(4,4,2204)],
  .other,
  .direct 1733000000 309428408 115484865 [],
  .direct 1733000000 352775547 109719834 [],
  .direct 1733000000 396226706 102448684 [],
  .direct 1733000000 439783873 93292810 [(4,4,1353)],
  .direct 1733000000 483449151 81587659 [(3,4,1236),(4,4,3191)],
  .other,
  .direct 1733000000 319769535 116673646 [],
  .direct 1733000000 363138975 110731473 [],
  .direct 1733000000 406612819 103270372 [],
  .direct 1733000000 450193073 93901789 [(4,4,1728)],
  .direct 1733000000 493881860 81941404 [(2,4,1032),(3,4,2340),(4,4,5449)],
  .other,
  .direct 1733000000 373507288 111681458 [],
  .direct 1733000000 417003894 104028201 [(4,4,1108)],
  .direct 1733000000 460607316 94442482 [(4,4,2321)]]
private theorem check3_089_0 : batchCheck ((contacts3_089.drop 0).take 17) cert3_089_0 = true := by decide +kernel
private def extra3_089_0 : List ExtraCert := [
  .light ⟨⟨100000000,99527182,13788475196,6553678,57986670⟩,⟨472818,6972132,46329000,65179700,130705776,25316940⟩,6,6,⟨⟨3845698,2653531,39200,967378,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99542826,13787741279,6564614,59046059⟩,⟨457174,6983692,46329000,65179700,130705776,25331017⟩,6,6,⟨⟨3845698,2653531,38667,967644,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99558500,13787006760,6566048,60096806⟩,⟨441500,6995223,46329000,65179700,130705776,25345146⟩,6,6,⟨⟨3845698,2653531,38134,967911,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_089_0 : Routed ((contacts3_089.drop 0).take 17) [] :=
  routed_complete (es := extra3_089_0) check3_089_0 (by decide +kernel) (by rfl)

private def cert3_089_17 : List RowCert := [
  .other,
  .other,
  .direct 1733000000 383880500 112571161 [],
  .direct 1733000000 427399947 104723345 [(4,4,1367)],
  .direct 1733000000 471026619 94915811 [(3,4,1313),(4,4,3412)],
  .other,
  .other,
  .direct 1733000000 437800994 105356833 [(4,4,1744)],
  .direct 1733000000 481450999 95322537 [(2,4,1194),(3,4,2722),(4,4,6182)],
  .other,
  .other,
  .direct 1733000000 448207051 105929557 [(4,4,2342)]]
private theorem check3_089_17 : batchCheck ((contacts3_089.drop 17).take 12) cert3_089_17 = true := by decide +kernel
private def extra3_089_17 : List ExtraCert := [
  .light ⟨⟨100000000,99506400,13789350163,8181248,58364288⟩,⟨493600,6934755,46329000,78322000,130705776,22764730⟩,9,6,⟨⟨3268215,2255068,61638,927669,1063220⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99574203,13786271636,6557939,61138874⟩,⟨425797,7006722,46329000,65179700,130705776,25359276⟩,6,6,⟨⟨3845698,2653531,37600,968178,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99521995,13788617143,8202487,59432698⟩,⟨478005,6946290,46329000,78322000,130705776,22777548⟩,9,6,⟨⟨3268215,2255068,61144,927916,1063220⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99589935,13785535906,6540204,62172182⟩,⟨410065,7018189,46329000,35805800,130705776,25373352⟩,6,6,⟨⟨3845698,2653531,37067,968444,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99537620,13787883525,8216159,60494396⟩,⟨462380,6957797,46232900,64103000,131315459,22790313⟩,9,6,⟨⟨3268215,2255068,60651,928162,1063220⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99605698,13784799566,6512717,63196609⟩,⟨394302,7029625,46033000,35805800,133205668,25387482⟩,6,6,⟨⟨3845698,2653531,36534,968711,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_089_17 : Routed ((contacts3_089.drop 17).take 12) [] :=
  routed_complete (es := extra3_089_17) check3_089_17 (by decide +kernel) (by rfl)

private def cert3_089_29 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_089_29 : batchCheck ((contacts3_089.drop 29).take 8) cert3_089_29 = true := by decide +kernel
private def extra3_089_29 : List ExtraCert := [
  .light ⟨⟨100000000,99485702,13790223738,9517127,58452202⟩,⟨514298,6897567,46232900,78322000,131315459,14986165⟩,9,6,⟨⟨3268215,2212581,62131,921686,1063220⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99553274,13787149305,8222265,61549387⟩,⟨446726,6969275,46232900,64103000,131315459,22803130⟩,9,6,⟨⟨3268215,2255068,60158,928409,1063220⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99621491,13784062616,6475305,64211983⟩,⟨378509,7041028,45974000,35805800,133026313,25401611⟩,6,6,⟨⟨3845698,2653531,36000,968978,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99501249,13789491607,9545995,59526972⟩,⟨498751,6909075,46232900,78322000,131315459,14997369⟩,9,6,⟨⟨3268215,2212581,61638,921933,1063220⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99568957,13786414483,8220786,62597654⟩,⟨431043,6980722,46232900,57296700,131315459,22815896⟩,9,6,⟨⟨3268215,2255068,59665,928655,1063220⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift10,listShift10_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99637314,13783325052,6427745,65218086⟩,⟨362686,7052397,45974000,35805800,133026313,25415688⟩,6,6,⟨⟨3845698,2653531,35467,969244,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99516826,13788758881,9568383,60596111⟩,⟨483174,6920557,46232900,64103000,131315459,22351620⟩,9,3,⟨⟨3268215,2451161,61144,946732,1063220⟩,3,[0, 3, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨listShift25,listShift25_entry⟩,
  .light ⟨⟨100000000,99584670,13785679056,8211679,63639157⟩,⟨415330,6992139,46232900,42250700,131315459,22828713⟩,9,6,⟨⟨3268215,2255068,59172,928902,1063220⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_089_29 : Routed ((contacts3_089.drop 29).take 8) [] :=
  routed_complete (es := extra3_089_29) check3_089_29 (by decide +kernel) (by rfl)

private def cert3_089_37 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .direct 2050000000 210136525 78034948 [(4,0,3582),(3,4,2001),(4,4,9419)],
  .direct 1800000000 222437742 58442193 [(2,0,3555),(4,0,1366),(2,3,1864),(2,4,9140),(3,4,1189),(4,4,7992)],
  .direct 1800000000 273845323 52594264 [(2,0,1863),(2,2,10289),(2,3,1143),(2,4,7810),(4,4,7940)]]
private theorem check3_089_37 : batchCheck ((contacts3_089.drop 37).take 10) cert3_089_37 = true := by decide +kernel
private def extra3_089_37 : List ExtraCert := [
  .light ⟨⟨100000000,99653168,13782586873,6369760,66214642⟩,⟨346832,7063731,45974000,33379100,133026313,25429817⟩,6,6,⟨⟨3845698,2653531,34934,969511,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99600413,13784943023,8194881,64673835⟩,⟨399587,7003524,46232900,42250700,131315459,22841478⟩,9,3,⟨⟨3268215,2255068,58679,929148,1063220⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99669052,13781848076,6301009,67201316⟩,⟨330948,7075028,45974000,26471400,133026313,25443947⟩,6,6,⟨⟨3845698,2653531,34400,969778,1042573⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99616186,13784206380,8170308,65701609⟩,⟨383814,7014877,46232900,33379100,131315459,25114458⟩,9,3,⟨⟨3268215,2585158,58186,955927,1063220⟩,3,[0, 3, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨listShift6,listShift6_entry⟩,
  .light ⟨⟨100000000,99684968,13781108659,6221085,68177702⟩,⟨315032,7086290,45974000,18996800,133026313,27985242⟩,6,3,⟨⟨3845698,3399597,33867,982117,1042573⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow6,shiftRow6_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99700914,13780368619,6129495,69143312⟩,⟨299086,7097513,46033000,14359400,133205668,28171339⟩,6,3,⟨⟨3845698,3461128,33334,982563,1042573⟩,3,[0, 3, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨listShift15,listShift15_entry⟩ ⟨listShift5,listShift5_entry⟩,
  .light ⟨⟨100000000,99716891,13779627955,6025653,70097561⟩,⟨283109,7108697,45831300,10130400,137021896,28967561⟩,3,3,⟨⟨4710000,4163640,18519,990700,1021508⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift43,listShift43_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩]
private theorem part3_089_37 : Routed ((contacts3_089.drop 37).take 10) [] :=
  routed_complete (es := extra3_089_37) check3_089_37 (by decide +kernel) (by rfl)

private def cert3_089_47 : List RowCert := [
  .direct 1800000000 313955267 39949250 [(2,2,8369),(2,4,7377)],
  .direct 1733000000 14291926 65459054 [],
  .direct 1733000000 73512099 77293431 [],
  .direct 1733000000 111422416 74378382 [],
  .direct 1733000000 154824730 72687646 [],
  .direct 1733000000 196929707 68892276 [],
  .direct 1733000000 239489991 63239312 [],
  .direct 1733000000 282051686 55020353 [],
  .direct 1733000000 324736113 42729522 [],
  .direct 1733000000 (-57824062) 114425417 [(3,3,1497)],
  .direct 1733000000 (-102958743) 60647654 [],
  .direct 1733000000 (-42850787) 75060665 [],
  .direct 1733000000 (-4672893) 76348881 [],
  .direct 1733000000 38191105 78399786 [],
  .direct 1733000000 80146992 78764564 [],
  .direct 1733000000 122414349 77847201 [],
  .direct 1733000000 164723188 75511757 []]
private theorem check3_089_47 : batchCheck ((contacts3_089.drop 47).take 17) cert3_089_47 = true := by decide +kernel
private def extra3_089_47 : List ExtraCert := [
  ]
private theorem part3_089_47 : Routed ((contacts3_089.drop 47).take 17) [] :=
  routed_complete (es := extra3_089_47) check3_089_47 (by decide +kernel) (by rfl)

theorem list3_089 : Routed contacts3_089 left3_089 :=
  (routed_append part3_089_0 (routed_append part3_089_17 (routed_append part3_089_29 (routed_append part3_089_37 part3_089_47))))

private def cert3_090_0 : List RowCert := [
  .direct 1733000000 207136784 71600500 [],
  .direct 1733000000 249642378 65802961 [],
  .direct 1733000000 292244977 57514827 [],
  .direct 1733000000 334945493 45343947 [],
  .direct 1733000000 (-122598282) 67227321 [],
  .direct 1733000000 (-77321678) 73650686 [],
  .direct 1733000000 (-36019364) 77717248 [],
  .direct 1733000000 6065644 80442353 [],
  .direct 1733000000 48112517 81834623 [],
  .direct 1733000000 90272281 81951170 [],
  .direct 1733000000 132517913 80775422 [],
  .direct 1733000000 174856442 78224838 [],
  .direct 1733000000 217288243 74131803 [],
  .direct 1733000000 259815127 68189553 [],
  .direct 1733000000 302438691 59814577 [],
  .direct 1733000000 345160679 47697135 [],
  .direct 1733000000 (-109420117) 72821025 [],
  .direct 1733000000 (-67832806) 78062178 [],
  .direct 1733000000 (-25887794) 81720326 [],
  .direct 1733000000 16105104 84043144 [],
  .direct 1733000000 58192040 85111124 [],
  .direct 1733000000 100367404 84952834 [],
  .direct 1733000000 142633735 83539372 [],
  .direct 1733000000 184992294 80781764 []]
private theorem check3_090_0 : batchCheck ((contacts3_090.drop 0).take 24) cert3_090_0 = true := by decide +kernel
private def extra3_090_0 : List ExtraCert := [
  ]
private theorem part3_090_0 : Routed ((contacts3_090.drop 0).take 24) [] :=
  routed_complete (es := extra3_090_0) check3_090_0 (by decide +kernel) (by rfl)

private def cert3_090_24 : List RowCert := [
  .direct 1733000000 227444633 76509319 [],
  .direct 1733000000 269992334 70418058 [],
  .direct 1733000000 312637061 61939656 [],
  .direct 1733000000 355380561 49826492 [],
  .direct 1733000000 (-141138822) 71164143 [],
  .direct 1733000000 (-99648945) 77629677 [],
  .direct 1733000000 (-57777698) 82241867 [],
  .direct 1733000000 (-15850643) 85472571 [],
  .direct 1733000000 26166918 87439145 [],
  .direct 1733000000 68272358 88209015 [],
  .direct 1733000000 110467541 87793473 [],
  .direct 1733000000 152753802 86154324 [],
  .direct 1733000000 195132621 83196576 [],
  .direct 1733000000 237605526 78746848 [],
  .direct 1733000000 280174117 72502754 [],
  .direct 1733000000 322840074 63907204 [],
  .direct 1733000000 365605158 51759250 [],
  .direct 1733000000 (-131455593) 76469959 [],
  .direct 1733000000 (-89611934) 82027955 [],
  .direct 1733000000 (-47753647) 86171601 [],
  .direct 1733000000 (-5804156) 89010302 [],
  .direct 1733000000 36232144 90653252 [],
  .direct 1733000000 78357091 91146091 [],
  .direct 1733000000 120571992 90488178 []]
private theorem check3_090_24 : batchCheck ((contacts3_090.drop 24).take 24) cert3_090_24 = true := by decide +kernel
private def extra3_090_24 : List ExtraCert := [
  ]
private theorem part3_090_24 : Routed ((contacts3_090.drop 24).take 24) [] :=
  routed_complete (es := extra3_090_24) check3_090_24 (by decide +kernel) (by rfl)

private def cert3_090_48 : List RowCert := [
  .direct 1733000000 162878271 88633238 [],
  .direct 1733000000 205277406 85481125 [],
  .direct 1733000000 247770941 80855783 [],
  .direct 1733000000 290360490 74455468 [],
  .direct 1733000000 333047746 65731069 [],
  .direct 1733000000 375834486 53516335 [],
  .direct 1733000000 (-121375650) 81056446 [],
  .direct 1733000000 (-79604898) 86168200 [],
  .direct 1733000000 (-37721865) 89873637 [],
  .direct 1733000000 4246080 92359507 [],
  .direct 1733000000 46301665 93703763 [],
  .direct 1733000000 88446109 93937315 [],
  .direct 1733000000 130680794 93049439 [],
  .direct 1733000000 173007149 90987048 [],
  .direct 1733000000 215426663 87645392 [],
  .direct 1733000000 257940893 82845724 []]
private theorem check3_090_48 : batchCheck ((contacts3_090.drop 48).take 16) cert3_090_48 = true := by decide +kernel
private def extra3_090_48 : List ExtraCert := [
  ]
private theorem part3_090_48 : Routed ((contacts3_090.drop 48).take 16) [] :=
  routed_complete (es := extra3_090_48) check3_090_48 (by decide +kernel) (by rfl)

theorem list3_090 : Routed contacts3_090 left3_090 :=
  (routed_append part3_090_0 (routed_append part3_090_24 part3_090_48))

end Halfspace.Two.Test
