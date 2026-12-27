import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert3_119_0 : List RowCert := [
  .direct 1733000000 261033423 106771257 [],
  .direct 1733000000 300127975 102737028 [],
  .direct 1733000000 339296955 97643762 [],
  .direct 1733000000 378541453 91298924 [],
  .direct 1733000000 417862607 83399793 [],
  .direct 1733000000 457261604 73425765 [(4,4,1057)],
  .direct 1733000000 496739684 60330431 [],
  .direct 1733000000 231367808 111274365 [],
  .direct 1733000000 270405019 108034020 [],
  .direct 1733000000 309515817 103862854 [],
  .direct 1733000000 348701259 98628931 [],
  .direct 1733000000 387962446 92135878 [],
  .direct 1733000000 427300523 84074925 [],
  .direct 1733000000 466716687 73914166 [(4,4,1309)],
  .direct 1733000000 506212188 60580047 [(3,4,1161)],
  .direct 1733000000 240726888 112618369 [],
  .direct 1733000000 279780177 109243099 [],
  .direct 1733000000 318907263 104935338 [],
  .direct 1733000000 358109213 99560239 [],
  .direct 1733000000 397387135 92917338 [],
  .direct 1733000000 436742185 84691281 [],
  .direct 1733000000 476175566 74337609 [(4,4,1681)],
  .direct 1733000000 515688541 60751922 [(3,4,2129)],
  .direct 1733000000 289158905 110400147 []]
private theorem check3_119_0 : batchCheck ((contacts3_119.drop 0).take 24) cert3_119_0 = true := by decide +kernel
private def extra3_119_0 : List ExtraCert := [
  ]
private theorem part3_119_0 : Routed ((contacts3_119.drop 0).take 24) [] :=
  routed_complete (es := extra3_119_0) check3_119_0 (by decide +kernel) (by rfl)

private def cert3_119_24 : List RowCert := [
  .direct 1733000000 328302324 105955978 [],
  .direct 1733000000 367520827 100439052 [],
  .direct 1733000000 406815532 93644547 [],
  .direct 1733000000 446187602 85249970 [(4,4,1097)],
  .direct 1733000000 485638252 74697002 [(4,4,2285)],
  .other,
  .direct 1733000000 298541211 111506669 [],
  .direct 1733000000 337701008 106926140 [],
  .direct 1733000000 376936111 101266605 [],
  .direct 1733000000 416247646 94318615 [],
  .direct 1733000000 455636785 85751954 [(4,4,1363)],
  .direct 1733000000 495104754 74993072 [(3,4,1392),(4,4,3437)],
  .other,
  .direct 1733000000 347103324 107847063 [],
  .direct 1733000000 386355073 102044014 [],
  .direct 1733000000 425683485 94940527 [],
  .direct 1733000000 465089744 86198058 [(4,4,1759)],
  .other]
private theorem check3_119_24 : batchCheck ((contacts3_119.drop 24).take 18) cert3_119_24 = true := by decide +kernel
private def extra3_119_24 : List ExtraCert := [
  .light ⟨⟨100000000,99582519,15187871947,6059245,58356874⟩,⟨417481,6257102,46329000,65179700,130705776,25772044⟩,6,6,⟨⟨4021162,2774601,33760,974180,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99595441,15187205997,6061756,59310742⟩,⟨404559,6266957,46329000,65179700,130705776,25783889⟩,6,6,⟨⟨4021162,2774601,33314,974403,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99552913,15189317942,7489005,57720926⟩,⟨447087,6218250,46329000,65179700,130705776,23630980⟩,9,6,⟨⟨3411715,2354083,53218,941936,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_119_24 : Routed ((contacts3_119.drop 24).take 18) [] :=
  routed_complete (es := extra3_119_24) check3_119_24 (by decide +kernel) (by rfl)

private def cert3_119_42 : List RowCert := [
  .other,
  .direct 1733000000 356509283 108719881 [],
  .direct 1733000000 395777723 102772285 [],
  .direct 1733000000 435123062 95511156 [(4,4,1108)],
  .direct 1733000000 474546490 86588979 [(4,4,2409)],
  .other,
  .other,
  .direct 1733000000 405204072 103452326 [],
  .direct 1733000000 444566384 96031271 [(4,4,1375)],
  .direct 1733000000 484007032 86925295 [(3,4,1492),(4,4,3697)],
  .other,
  .other,
  .direct 1733000000 414634128 104084951 [],
  .direct 1733000000 454013464 96501543 [(4,4,1772)]]
private theorem check3_119_42 : batchCheck ((contacts3_119.drop 42).take 14) cert3_119_42 = true := by decide +kernel
private def extra3_119_42 : List ExtraCert := [
  .light ⟨⟨100000000,99608383,15186539596,6056559,60257546⟩,⟨391617,6276797,46329000,65179700,130705776,25795734⟩,6,6,⟨⟨4021162,2774601,32868,974626,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99565784,15188653084,7506989,58688708⟩,⟨434216,6228100,46329000,65179700,130705776,23641780⟩,9,6,⟨⟨3411715,2354083,52803,942143,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99621346,15185872745,6043601,61197232⟩,⟨378654,6286622,46329000,65179700,130705776,25807579⟩,6,6,⟨⟨4021162,2774601,32422,974849,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99578675,15187987780,7518790,59650943⟩,⟨421325,6237935,46329000,65179700,130705776,23652631⟩,9,6,⟨⟨3411715,2354083,52388,942351,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99634329,15185205441,6022802,62129725⟩,⟨365671,6296430,46329000,35805800,130705776,25819423⟩,6,6,⟨⟨4021162,2774601,31976,975072,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_119_42 : Routed ((contacts3_119.drop 42).take 14) [] :=
  routed_complete (es := extra3_119_42) check3_119_42 (by decide +kernel) (by rfl)

private def cert3_119_56 : List RowCert := [
  .other,
  .other,
  .other,
  .direct 1733000000 463464310 96922549 [(4,4,2425)],
  .other,
  .other,
  .other,
  .direct 1733000000 472918932 97294784 [(4,4,3689)]]
private theorem check3_119_56 : batchCheck ((contacts3_119.drop 56).take 8) cert3_119_56 = true := by decide +kernel
private def extra3_119_56 : List ExtraCert := [
  .light ⟨⟨100000000,99536262,15190097478,8680306,57798605⟩,⟨463738,6189392,46329000,65179700,130705776,15767267⟩,9,6,⟨⟨3411715,2309731,53634,937054,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99591586,15187322028,7524410,60607637⟩,⟨408414,6247755,46141800,65179700,132287565,23663430⟩,9,6,⟨⟨3411715,2354083,51973,942558,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99647332,15184537683,5994047,63054910⟩,⟨352668,6306222,46033000,35805800,133205668,25831321⟩,6,6,⟨⟨4021162,2774601,31529,975296,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99549102,15189433260,8704162,58771343⟩,⟨450898,6199220,46141800,65179700,132287565,15776753⟩,9,6,⟨⟨3411715,2309731,53218,937262,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99604516,15186655827,7523840,61558783⟩,⟨395484,6257559,46141800,65179700,132287565,23674281⟩,9,6,⟨⟨3411715,2354083,51558,942766,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99660356,15183869470,5957188,63972641⟩,⟨339644,6315996,46033000,35805800,133205668,25843166⟩,6,6,⟨⟨4021162,2774601,31083,975519,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_119_56 : Routed ((contacts3_119.drop 56).take 8) [] :=
  routed_complete (es := extra3_119_56) check3_119_56 (by decide +kernel) (by rfl)

theorem list3_119 : Routed contacts3_119 left3_119 :=
  (routed_append part3_119_0 (routed_append part3_119_24 (routed_append part3_119_42 part3_119_56)))

private def cert3_120_0 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_120_0 : batchCheck ((contacts3_120.drop 0).take 8) cert3_120_0 = true := by decide +kernel
private def extra3_120_0 : List ExtraCert := [
  .light ⟨⟨100000000,99561961,15188768597,8722695,59739395⟩,⟨438039,6209033,46141800,65179700,132287565,15786192⟩,9,6,⟨⟨3411715,2309731,52803,937469,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99617467,15185989176,7517053,62504354⟩,⟨382533,6267348,46141800,57296700,132287565,23685133⟩,9,6,⟨⟨3411715,2354083,51142,942974,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift10,listShift10_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99673400,15183200801,5912042,64882736⟩,⟨326600,6325753,45974000,35805800,133026313,25855011⟩,6,6,⟨⟨4021162,2774601,30637,975742,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99574840,15188103490,8735919,60702772⟩,⟨425160,6218832,46141800,65179700,132287565,15795678⟩,9,6,⟨⟨3411715,2309731,52388,937677,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99630438,15185322074,7504006,63444310⟩,⟨369562,6277121,46141800,42250700,132287565,23695932⟩,9,6,⟨⟨3411715,2354083,50727,943181,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99686465,15182531674,5858382,65784972⟩,⟨313535,6335493,45974000,35805800,133026313,25866856⟩,6,6,⟨⟨4021162,2774601,30191,975965,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99587739,15187437935,8743837,61661483⟩,⟨412261,6228615,46141800,65179700,132287565,24751327⟩,9,3,⟨⟨3411715,2899957,51973,968487,1057555⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift24,listShift24_entry⟩,
  .light ⟨⟨100000000,99643429,15184654518,7484641,64378597⟩,⟨356571,6286877,46141800,42250700,132287565,23706783⟩,9,6,⟨⟨3411715,2354083,50312,943389,1057555⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_120_0 : Routed ((contacts3_120.drop 0).take 8) [] :=
  routed_complete (es := extra3_120_0) check3_120_0 (by decide +kernel) (by rfl)

private def cert3_120_8 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_120_8 : batchCheck ((contacts3_120.drop 8).take 8) cert3_120_8 = true := by decide +kernel
private def extra3_120_8 : List ExtraCert := [
  .light ⟨⟨100000000,99699550,15181862087,5795939,66679082⟩,⟨300450,6345213,45974000,26471400,133026313,25878700⟩,6,6,⟨⟨4021162,2774601,29745,976188,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99656440,15183986509,7458884,65307138⟩,⟨343560,6296615,46141800,33379100,132287565,23717582⟩,9,3,⟨⟨3411715,2354083,49897,943596,1057555⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99712657,15181192040,5724389,67564742⟩,⟨287343,6354915,45974000,26471400,133026313,28214951⟩,6,6,⟨⟨4021162,3554707,29299,984831,1038724⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99669472,15183318044,7426642,66229846⟩,⟨330528,6306337,46141800,33379100,132287565,24064042⟩,9,3,⟨⟨3411715,2490551,49481,954818,1057555⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨listShift4,listShift4_entry⟩,
  .light ⟨⟨100000000,99725784,15180521531,5643352,68441575⟩,⟨274216,6364598,45974000,18996800,133026313,28225305⟩,6,3,⟨⟨4021162,3554707,28852,985054,1038724⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow6,shiftRow6_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99738933,15179850559,5552375,69309129⟩,⟨261067,6374262,45974000,14359400,133026313,28406706⟩,6,3,⟨⟨4021162,3619045,28406,985384,1038724⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift15,listShift15_entry⟩ ⟨listShift5,listShift5_entry⟩,
  .light ⟨⟨100000000,99752102,15179179122,5450922,70166872⟩,⟨247898,6383904,45831300,9852500,137021896,29085367⟩,3,3,⟨⟨4933648,4361344,15943,992012,1019546⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift34,listShift34_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .pair ⟨3,3,1,0,[(2,34)],1000000000,4407922860000000000,259289580000000000,1,781763105,836340630,1733000000,408015027,[]⟩]
private theorem part3_120_8 : Routed ((contacts3_120.drop 8).take 8) [] :=
  routed_complete (es := extra3_120_8) check3_120_8 (by decide +kernel) (by rfl)

private def cert3_120_16 : List RowCert := [
  .other,
  .direct 1733000000 121023629 62418129 [(4,4,1071)],
  .direct 1733000000 170945042 66847295 [(2,4,1317)],
  .direct 1733000000 206168835 61644209 [(2,2,1567)],
  .direct 1733000000 245559790 56449281 [],
  .direct 1733000000 283871882 48731387 [],
  .direct 1733000000 322579051 37355084 [],
  .direct 1733000000 (-3186954) 77203130 [],
  .direct 1733000000 22070628 70012567 [],
  .direct 1733000000 63372654 72654288 [],
  .direct 1733000000 100838143 72024131 [],
  .direct 1733000000 139332522 70726509 [],
  .direct 1733000000 177654481 68164694 [],
  .direct 1733000000 216106131 64269772 [],
  .direct 1733000000 254612101 58741776 [],
  .direct 1733000000 293192886 51028649 [],
  .direct 1733000000 331844450 39850946 [],
  .direct 1733000000 (-100121588) 73992641 [],
  .direct 1733000000 (-84040397) 64738542 [],
  .direct 1733000000 (-41681896) 70801936 [],
  .direct 1733000000 (-4522902) 73110951 [],
  .direct 1733000000 33783768 74767429 []]
private theorem check3_120_16 : batchCheck ((contacts3_120.drop 16).take 22) cert3_120_16 = true := by decide +kernel
private def extra3_120_16 : List ExtraCert := [
  .pair ⟨3,1,-1,4,[(2,36),(4,1)],1000000000,17672631900000000000,477638700000000000,1,720987020,810842014,1733000000,355968092,[]⟩]
private theorem part3_120_16 : Routed ((contacts3_120.drop 16).take 22) [] :=
  routed_complete (es := extra3_120_16) check3_120_16 (by decide +kernel) (by rfl)

private def cert3_120_38 : List RowCert := [
  .direct 1733000000 71926429 75308180 [],
  .direct 1733000000 110185463 74825120 [],
  .direct 1733000000 148500732 73270340 [],
  .direct 1733000000 186886701 70558296 [],
  .direct 1733000000 225341192 66530003 [],
  .direct 1733000000 263865858 60904801 [],
  .direct 1733000000 302461506 53154654 [],
  .direct 1733000000 341129188 42091452 [],
  .direct 1733000000 (-109995852) 65801923 [],
  .direct 1733000000 (-71156398) 70695128 [],
  .direct 1733000000 (-33306219) 74148782 [],
  .direct 1733000000 4788372 76495951 [],
  .direct 1733000000 42915628 77803689 [],
  .direct 1733000000 81114742 78112456 [],
  .direct 1733000000 119379329 77420453 [],
  .direct 1733000000 157711642 75685411 [],
  .direct 1733000000 196112283 72817123 [],
  .direct 1733000000 234582223 68656450 [],
  .direct 1733000000 273122395 62928153 [],
  .direct 1733000000 311733784 55122819 [],
  .direct 1733000000 350417410 44122468 [],
  .direct 1733000000 (-138414008) 64711160 [],
  .direct 1733000000 (-100059755) 70242818 [],
  .direct 1733000000 (-62167507) 74522471 []]
private theorem check3_120_38 : batchCheck ((contacts3_120.drop 38).take 24) cert3_120_38 = true := by decide +kernel
private def extra3_120_38 : List ExtraCert := [
  ]
private theorem part3_120_38 : Routed ((contacts3_120.drop 38).take 24) [] :=
  routed_complete (es := extra3_120_38) check3_120_38 (by decide +kernel) (by rfl)

private def cert3_120_62 : List RowCert := [
  .direct 1733000000 (-24141445) 77607287 [],
  .direct 1733000000 13938827 79640435 []]
private theorem check3_120_62 : batchCheck ((contacts3_120.drop 62).take 2) cert3_120_62 = true := by decide +kernel
private def extra3_120_62 : List ExtraCert := [
  ]
private theorem part3_120_62 : Routed ((contacts3_120.drop 62).take 2) [] :=
  routed_complete (es := extra3_120_62) check3_120_62 (by decide +kernel) (by rfl)

theorem list3_120 : Routed contacts3_120 left3_120 :=
  (routed_append part3_120_0 (routed_append part3_120_8 (routed_append part3_120_16 (routed_append part3_120_38 part3_120_62))))

end Halfspace.Two.Test
