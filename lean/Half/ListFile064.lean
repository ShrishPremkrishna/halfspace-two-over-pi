import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert3_129_0 : List RowCert := [
  .direct 1733000000 358117159 96880078 [],
  .direct 1733000000 396343416 90420472 [],
  .direct 1733000000 434640478 82451873 [],
  .direct 1733000000 473009385 72459750 [(4,4,1406)],
  .direct 1733000000 511451218 59408617 [(3,4,1393)],
  .direct 1733000000 252978506 110945381 [],
  .direct 1733000000 291013077 107477335 [],
  .direct 1733000000 329115757 103117421 [],
  .direct 1733000000 367287478 97733969 [],
  .direct 1733000000 405529207 91132022 [],
  .direct 1733000000 443841948 83005717 [],
  .direct 1733000000 482226747 72828128 [(4,4,1838)],
  .other,
  .direct 1733000000 300156361 108544918 [],
  .direct 1733000000 338274160 104056564 [],
  .direct 1733000000 376461193 98538931 [],
  .direct 1733000000 414718435 91792855 [],
  .direct 1733000000 453046897 83505498 [(4,4,1166)],
  .direct 1733000000 491447634 73136293 [(3,4,1004),(4,4,2572)],
  .other]
private theorem check3_129_0 : batchCheck ((contacts3_129.drop 0).take 20) cert3_129_0 = true := by decide +kernel
private def extra3_129_0 : List ExtraCert := [
  .light ⟨⟨100000000,99587359,15588183261,5928750,57782365⟩,⟨412641,6072207,46329000,65179700,130705776,25871462⟩,6,6,⟨⟨4069905,2808234,32739,975595,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99599620,15587534787,5934619,58714626⟩,⟨400380,6081652,46329000,65179700,130705776,25882786⟩,6,6,⟨⟨4069905,2808234,32313,975808,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_129_0 : Routed ((contacts3_129.drop 0).take 20) [] :=
  routed_complete (es := extra3_129_0) check3_129_0 (by decide +kernel) (by rfl)

private def cert3_129_20 : List RowCert := [
  .direct 1733000000 309302969 109565634 [],
  .direct 1733000000 347435926 104948722 [],
  .direct 1733000000 385638313 99296033 [],
  .direct 1733000000 423911109 92403928 [],
  .direct 1733000000 462255336 83952034 [(4,4,1465)],
  .direct 1733000000 500672054 73384825 [(3,4,1747),(4,4,4121)],
  .other,
  .direct 1733000000 356601064 105794977 [],
  .direct 1733000000 394818844 100006245 [],
  .direct 1733000000 433107238 92966090 [],
  .direct 1733000000 471467272 84346019 [(4,4,1926)],
  .other,
  .other,
  .direct 1733000000 365769582 106596312 [],
  .direct 1733000000 404002797 100670440 [],
  .direct 1733000000 442306830 93480091 [(4,4,1176)],
  .direct 1733000000 480682716 84688038 [(3,4,1055),(4,4,2726)]]
private theorem check3_129_20 : batchCheck ((contacts3_129.drop 20).take 17) cert3_129_20 = true := by decide +kernel
private def extra3_129_20 : List ExtraCert := [
  .light ⟨⟨100000000,99611900,15586885899,5933222,59640212⟩,⟨388100,6091085,46329000,65179700,130705776,25894057⟩,6,6,⟨⟨4069905,2808234,31888,976020,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99571587,15588940703,7325896,58097451⟩,⟨428413,6045119,46329000,65179700,130705776,23846656⟩,9,6,⟨⟨3451620,2381617,50932,945449,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99624197,15586236594,5924526,60559094⟩,⟨375803,6100503,46329000,65179700,130705776,25905382⟩,6,6,⟨⟨4069905,2808234,31463,976233,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_129_20 : Routed ((contacts3_129.drop 20).take 17) [] :=
  routed_complete (es := extra3_129_20) check3_129_20 (by decide +kernel) (by rfl)

private def cert3_129_37 : List RowCert := [
  .other,
  .other,
  .direct 1733000000 413190179 101289404 [],
  .direct 1733000000 451509894 93946591 [(4,4,1476)],
  .direct 1733000000 489901676 84978567 [(3,4,1908),(4,4,4488)],
  .other,
  .other,
  .direct 1733000000 422381000 101863843 [],
  .direct 1733000000 460716439 94366161 [(4,4,1939)],
  .other,
  .other]
private theorem check3_129_37 : batchCheck ((contacts3_129.drop 37).take 11) cert3_129_37 = true := by decide +kernel
private def extra3_129_37 : List ExtraCert := [
  .light ⟨⟨100000000,99583820,15588292820,7339781,59036883⟩,⟨416180,6054543,46329000,65179700,130705776,23856999⟩,9,6,⟨⟨3451620,2381617,50536,945647,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99636513,15585586872,5908470,61471212⟩,⟨363487,6109909,46329000,65179700,130705776,25916653⟩,6,6,⟨⟨4069905,2808234,31038,976445,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99596071,15587644524,7347816,59971056⟩,⟨403929,6063956,46329000,65179700,130705776,23867395⟩,9,6,⟨⟨3451620,2381617,50139,945846,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99648847,15584936732,5884966,62376480⟩,⟨351153,6119302,46033000,35805800,133205668,25927977⟩,6,6,⟨⟨4069905,2808234,30613,976658,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99555860,15589697276,8483950,58174687⟩,⟨444140,6018136,46141800,65179700,132287565,15961746⟩,9,6,⟨⟨3451620,2336746,51328,940843,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99608340,15586995813,7349996,60899966⟩,⟨391660,6073356,46141800,65179700,132287565,23877739⟩,9,6,⟨⟨3451620,2381617,49743,946044,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_129_37 : Routed ((contacts3_129.drop 37).take 11) [] :=
  routed_complete (es := extra3_129_37) check3_129_37 (by decide +kernel) (by rfl)

private def cert3_129_48 : List RowCert := [
  .other,
  .direct 1733000000 469926474 94739293 [(3,4,1043),(4,4,2738)],
  .other,
  .other,
  .other,
  .direct 1733000000 479140008 95066400 [(4,4,4444)],
  .other,
  .other,
  .other]
private theorem check3_129_48 : batchCheck ((contacts3_129.drop 48).take 9) cert3_129_48 = true := by decide +kernel
private def extra3_129_48 : List ExtraCert := [
  .light ⟨⟨100000000,99661199,15584286171,5853894,63274781⟩,⟨338801,6128680,46033000,35805800,133205668,25939248⟩,6,6,⟨⟨4069905,2808234,30188,976870,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99568065,15589049980,8503766,59119211⟩,⟨431935,6027541,46141800,65179700,132287565,15970787⟩,9,6,⟨⟨3451620,2336746,50932,941041,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99620627,15586346688,7346305,61823596⟩,⟨379373,6082742,46141800,35805800,132287565,23888083⟩,9,6,⟨⟨3451620,2381617,49347,946242,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99673570,15583635190,5815104,64165964⟩,⟨326430,6138044,45974000,35805800,133026313,25950572⟩,6,6,⟨⟨4069905,2808234,29762,977083,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99580288,15588402273,8518545,60059286⟩,⟨419712,6036933,46141800,65179700,132287565,15979829⟩,9,6,⟨⟨3451620,2336746,50536,941239,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99632932,15585697146,7336712,62741920⟩,⟨367068,6092116,46141800,35805800,132287565,23898426⟩,9,6,⟨⟨3451620,2381617,48950,946440,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99685959,15582983787,5768411,65049846⟩,⟨314041,6147393,45974000,35805800,133026313,25961897⟩,6,6,⟨⟨4069905,2808234,29337,977296,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_129_48 : Routed ((contacts3_129.drop 48).take 9) [] :=
  routed_complete (es := extra3_129_48) check3_129_48 (by decide +kernel) (by rfl)

private def cert3_129_57 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_129_57 : batchCheck ((contacts3_129.drop 57).take 7) cert3_129_57 = true := by decide +kernel
private def extra3_129_57 : List ExtraCert := [
  .light ⟨⟨100000000,99592529,15587754153,8528293,60994920⟩,⟨407471,6046313,46141800,65179700,132287565,15988871⟩,9,6,⟨⟨3451620,2336746,50139,941437,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99645256,15585047186,7321169,63654891⟩,⟨354744,6101476,46141800,35805800,132287565,23908770⟩,9,6,⟨⟨3451620,2381617,48554,946638,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99698367,15582331961,5713591,65926206⟩,⟨301633,6156727,45974000,35805800,133026313,25973168⟩,6,6,⟨⟨4069905,2808234,28912,977508,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99604788,15587105620,8533009,61926111⟩,⟨395212,6055681,46141800,35805800,132287565,24874702⟩,9,3,⟨⟨3451620,2933877,49743,970204,1056118⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨listShift24,listShift24_entry⟩,
  .light ⟨⟨100000000,99657597,15584396807,7299617,64562452⟩,⟨342403,6110822,46141800,35805800,132287565,23919166⟩,9,6,⟨⟨3451620,2381617,48157,946837,1056118⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99710793,15581679711,5650376,66794777⟩,⟨289207,6166045,45974000,26471400,133026313,25984492⟩,6,6,⟨⟨4069905,2808234,28487,977721,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99669957,15583746009,7271978,65464525⟩,⟨330043,6120154,46141800,35805800,132287565,23929509⟩,9,3,⟨⟨3451620,2381617,47761,947035,1056118⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_129_57 : Routed ((contacts3_129.drop 57).take 7) [] :=
  routed_complete (es := extra3_129_57) check3_129_57 (by decide +kernel) (by rfl)

theorem list3_129 : Routed contacts3_129 left3_129 :=
  (routed_append part3_129_0 (routed_append part3_129_20 (routed_append part3_129_37 (routed_append part3_129_48 part3_129_57))))

private def cert3_130_0 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .direct 1733000000 143909718 71648440 [(4,4,1172)],
  .direct 1733000000 170942445 63140466 [(2,4,1275)],
  .direct 1733000000 211273634 60628190 [(2,2,1544)]]
private theorem check3_130_0 : batchCheck ((contacts3_130.drop 0).take 10) cert3_130_0 = true := by decide +kernel
private def extra3_130_0 : List ExtraCert := [
  .light ⟨⟨100000000,99723239,15581027034,5578450,67655247⟩,⟨276761,6175349,45974000,23768300,133026313,28273964⟩,6,6,⟨⟨4069905,3597796,28062,985531,1037750⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift14,listShift14_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99682336,15583094789,7238159,66361020⟩,⟨317664,6129472,46141800,33379100,132287565,25490620⟩,9,3,⟨⟨3451620,2554198,47365,959541,1056118⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨listShift3,listShift3_entry⟩,
  .light ⟨⟨100000000,99735703,15580373931,5497439,68507240⟩,⟨264297,6184636,45974000,18996800,133026313,28283817⟩,6,3,⟨⟨4069905,3597796,27637,985743,1037750⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow6,shiftRow6_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99748186,15579720400,5406900,69350317⟩,⟨251814,6193907,45974000,14359400,133026313,28464272⟩,6,3,⟨⟨4069905,3662914,27211,986049,1037750⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift15,listShift15_entry⟩ ⟨listShift5,listShift5_entry⟩,
  .light ⟨⟨100000000,99760688,15579066440,5306314,70183959⟩,⟨239312,6203161,45831300,9852500,137021896,29114479⟩,3,3,⟨⟨4995709,4416206,15318,992328,1019050⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift34,listShift34_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .pair ⟨3,3,-1,6,[(2,35),(6,1)],1000000000,8730509908860759493,0,118085151774817121,707106782,805609474,1733000000,292406969,[]⟩,
  .pair ⟨3,1,1,2,[(2,38)],1000000000,34873993616000000000,942540368000000000,670964794955027130,744090644,820017798,1733000000,415738717,[]⟩]
private theorem part3_130_0 : Routed ((contacts3_130.drop 0).take 10) [] :=
  routed_complete (es := extra3_130_0) check3_130_0 (by decide +kernel) (by rfl)

private def cert3_130_10 : List RowCert := [
  .direct 1733000000 247946207 55008674 [],
  .direct 1733000000 285730912 47464021 [],
  .direct 1733000000 323285300 36378322 [],
  .direct 1733000000 (-12501126) 62762254 [],
  .direct 1733000000 35126967 71887620 [],
  .direct 1733000000 69753119 70914104 [],
  .direct 1733000000 107641822 70778851 [],
  .direct 1733000000 144793594 69237241 [],
  .direct 1733000000 182209711 66633834 [],
  .direct 1733000000 219637986 62734078 [],
  .direct 1733000000 257143883 57268269 [],
  .direct 1733000000 294711568 49700341 [],
  .direct 1733000000 332346251 38789413 [],
  .direct 1733000000 (-79690621) 104357948 [(3,3,1333)],
  .direct 1733000000 (-119082820) 54353092 [],
  .direct 1733000000 (-66653642) 68053902 [],
  .direct 1733000000 (-32752150) 69780586 [],
  .direct 1733000000 4984764 72390019 [],
  .direct 1733000000 41985819 73649852 [],
  .direct 1733000000 79219489 73990322 [],
  .direct 1733000000 116476609 73346672 [],
  .direct 1733000000 153804465 71688972 [],
  .direct 1733000000 191193302 68928423 [],
  .direct 1733000000 228646330 64908579 []]
private theorem check3_130_10 : batchCheck ((contacts3_130.drop 10).take 24) cert3_130_10 = true := by decide +kernel
private def extra3_130_10 : List ExtraCert := [
  ]
private theorem part3_130_10 : Routed ((contacts3_130.drop 10).take 24) [] :=
  routed_complete (es := extra3_130_10) check3_130_10 (by decide +kernel) (by rfl)

private def cert3_130_34 : List RowCert := [
  .direct 1733000000 266163805 59356374 [],
  .direct 1733000000 303746707 51759903 [],
  .direct 1733000000 341395883 40970414 [],
  .direct 1733000000 (-137127029) 60071534 [],
  .direct 1733000000 (-96832401) 66327394 [],
  .direct 1733000000 (-60419001) 70425423 [],
  .direct 1733000000 (-23284049) 73487280 [],
  .direct 1733000000 13792899 75498823 [],
  .direct 1733000000 50951722 76547542 [],
  .direct 1733000000 88167245 76659331 [],
  .direct 1733000000 125445176 75825803 [],
  .direct 1733000000 162785273 74001931 [],
  .direct 1733000000 200188508 71097365 [],
  .direct 1733000000 237655637 66956158 [],
  .direct 1733000000 275187493 61310823 [],
  .direct 1733000000 312784926 53668335 [],
  .direct 1733000000 350448823 42949443 [],
  .direct 1733000000 (-125139544) 65202892 [],
  .direct 1733000000 (-88451681) 70273256 [],
  .direct 1733000000 (-51427532) 74043594 [],
  .direct 1733000000 (-14383829) 76748191 [],
  .direct 1733000000 22725478 78478480 [],
  .direct 1733000000 59894123 79288233 [],
  .direct 1733000000 97123940 79193739 []]
private theorem check3_130_34 : batchCheck ((contacts3_130.drop 34).take 24) cert3_130_34 = true := by decide +kernel
private def extra3_130_34 : List ExtraCert := [
  ]
private theorem part3_130_34 : Routed ((contacts3_130.drop 34).take 24) [] :=
  routed_complete (es := extra3_130_34) check3_130_34 (by decide +kernel) (by rfl)

private def cert3_130_58 : List RowCert := [
  .direct 1733000000 134415466 78179585 [],
  .direct 1733000000 171769487 76196166 [],
  .direct 1733000000 209186773 73150864 [],
  .direct 1733000000 246668127 68887864 [],
  .direct 1733000000 284214378 63144005 [],
  .direct 1733000000 321826385 55440974 []]
private theorem check3_130_58 : batchCheck ((contacts3_130.drop 58).take 6) cert3_130_58 = true := by decide +kernel
private def extra3_130_58 : List ExtraCert := [
  ]
private theorem part3_130_58 : Routed ((contacts3_130.drop 58).take 6) [] :=
  routed_complete (es := extra3_130_58) check3_130_58 (by decide +kernel) (by rfl)

theorem list3_130 : Routed contacts3_130 left3_130 :=
  (routed_append part3_130_0 (routed_append part3_130_10 (routed_append part3_130_34 part3_130_58)))

end Halfspace.Two.Test
