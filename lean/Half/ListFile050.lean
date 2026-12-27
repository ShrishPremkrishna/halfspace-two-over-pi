import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert3_101_0 : List RowCert := [
  .direct 1733000000 411375001 87471190 [],
  .direct 1733000000 453064678 76967547 [(4,4,1150)],
  .direct 1733000000 494848918 63034609 [],
  .direct 1733000000 214152833 115950056 [],
  .direct 1733000000 255412289 112822584 [],
  .direct 1733000000 296758905 108669183 [],
  .direct 1733000000 338194091 103348657 [],
  .direct 1733000000 379719317 96648871 [],
  .direct 1733000000 421336126 88233840 [],
  .direct 1733000000 463046138 77520464 [(4,4,1439)],
  .direct 1733000000 504851055 63319020 [(3,4,1343)],
  .direct 1733000000 265299358 114188651 [],
  .direct 1733000000 306665142 109879972 [],
  .direct 1733000000 348119784 104399705 [],
  .direct 1733000000 389664768 97530997 [],
  .direct 1733000000 431301651 88930347 [],
  .direct 1733000000 473032064 78000353 [(4,4,1873)],
  .other,
  .direct 1733000000 275190596 115495374 [],
  .direct 1733000000 316575605 111031932 [],
  .direct 1733000000 358049763 105391432 [],
  .direct 1733000000 399614567 98352019 []]
private theorem check3_101_0 : batchCheck ((contacts3_101.drop 0).take 22) cert3_101_0 = true := by decide +kernel
private def extra3_101_0 : List ExtraCert := [
  .light ⟨⟨100000000,99544314,14388603381,6322639,57573800⟩,⟨455686,6640464,46329000,65179700,130705776,25521150⟩,6,6,⟨⟨3921858,2706082,36983,970432,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_101_0 : Routed ((contacts3_101.drop 0).take 22) [] :=
  routed_complete (es := extra3_101_0) check3_101_0 (by decide +kernel) (by rfl)

private def cert3_101_22 : List RowCert := [
  .direct 1733000000 441271586 89562049 [(4,4,1197)],
  .direct 1733000000 483022468 78408309 [(4,4,2595)],
  .other,
  .direct 1733000000 326490306 112126725 [],
  .direct 1733000000 367984040 106325336 [],
  .direct 1733000000 409568727 99113276 [],
  .direct 1733000000 451245948 90130104 [(4,4,1501)],
  .direct 1733000000 493017366 78745209 [(3,4,1660),(4,4,4058)],
  .other,
  .direct 1733000000 336409257 113165864 [],
  .direct 1733000000 377922628 107202766 [],
  .direct 1733000000 419527259 99815956 [],
  .direct 1733000000 461224747 90635502 [(4,4,1964)],
  .other,
  .other,
  .direct 1733000000 387865538 108024936 []]
private theorem check3_101_22 : batchCheck ((contacts3_101.drop 22).take 16) cert3_101_22 = true := by decide +kernel
private def extra3_101_22 : List ExtraCert := [
  .light ⟨⟨100000000,99558681,14387900510,6334472,58589734⟩,⟨441319,6651257,46329000,65179700,130705776,25534243⟩,6,6,⟨⟨3921858,2706082,36490,970679,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99573074,14387197111,6337650,59597768⟩,⟨426926,6662029,46329000,65179700,130705776,25547282⟩,6,6,⟨⟨3921858,2706082,35997,970925,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99525450,14389435114,7863677,57926648⟩,⟨474550,6607066,46329000,65179700,130705776,23161666⟩,9,6,⟨⟨3330472,2298025,57842,934244,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99587491,14386493180,6332145,60597879⟩,⟨412509,6672778,46329000,65179700,130705776,25560375⟩,6,6,⟨⟨3921858,2706082,35503,971172,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_101_22 : Routed ((contacts3_101.drop 22).take 16) [] :=
  routed_complete (es := extra3_101_22) check3_101_22 (by decide +kernel) (by rfl)

private def cert3_101_38 : List RowCert := [
  .direct 1733000000 429490177 100461108 [(4,4,1209)],
  .direct 1733000000 471207999 91079081 [(3,4,1041),(4,4,2751)],
  .other,
  .other,
  .direct 1733000000 397812783 108792940 [],
  .direct 1733000000 439457495 101049654 [(4,4,1515)],
  .direct 1733000000 481195716 91461533 [(3,4,1802),(4,4,4404)],
  .other,
  .other,
  .direct 1733000000 449429224 101582397 [(4,4,1980)],
  .other,
  .other]
private theorem check3_101_38 : batchCheck ((contacts3_101.drop 38).take 12) cert3_101_38 = true := by decide +kernel
private def extra3_101_38 : List ExtraCert := [
  .light ⟨⟨100000000,99539777,14388733017,7884376,58950343⟩,⟨460223,6617835,46329000,65179700,130705776,23173525⟩,9,6,⟨⟨3330472,2298025,57385,934472,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99601934,14385788718,6317898,61590006⟩,⟨398066,6683504,46329000,35805800,130705776,25573468⟩,6,6,⟨⟨3921858,2706082,35010,971419,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99554130,14388030394,7898148,59967862⟩,⟨445870,6628585,46329000,65179700,130705776,23185437⟩,9,6,⟨⟨3330472,2298025,56928,934701,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99616402,14385083722,6294807,62574052⟩,⟨383598,6694206,46033000,35805800,133205668,25586508⟩,6,6,⟨⟨3921858,2706082,34517,971665,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99506653,14390265667,9133061,58009528⟩,⟨493347,6573823,46141800,65179700,132287565,15344017⟩,9,6,⟨⟨3330472,2254729,58300,928761,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99568507,14387327244,7904999,60979213⟩,⟨431493,6639312,46141800,65179700,132287565,23197297⟩,9,6,⟨⟨3330472,2298025,56471,934929,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_101_38 : Routed ((contacts3_101.drop 38).take 12) [] :=
  routed_complete (es := extra3_101_38) check3_101_38 (by decide +kernel) (by rfl)

private def cert3_101_50 : List RowCert := [
  .other,
  .direct 1733000000 459405379 102060029 [(4,4,2769)],
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_101_50 : batchCheck ((contacts3_101.drop 50).take 8) cert3_101_50 = true := by decide +kernel
private def extra3_101_50 : List ExtraCert := [
  .light ⟨⟨100000000,99630895,14384378190,6262734,63549882⟩,⟨369105,6704884,46033000,35805800,133205668,25599601⟩,6,6,⟨⟨3921858,2706082,34024,971912,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99520941,14389564339,9160421,59038785⟩,⟨479059,6584568,46141800,65179700,132287565,15354430⟩,9,6,⟨⟨3330472,2254729,57842,928990,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99582908,14386623565,7904914,61984384⟩,⟨417092,6650015,46141800,57296700,132287565,23209209⟩,9,6,⟨⟨3330472,2298025,56013,935158,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift10,listShift10_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99645413,14383672120,6221501,64517321⟩,⟨354587,6715536,45974000,35805800,133026313,25612641⟩,6,6,⟨⟨3921858,2706082,33531,972158,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99535254,14388862487,9181834,60062844⟩,⟨464746,6595293,46141800,65179700,132287565,15364797⟩,9,6,⟨⟨3330472,2254729,57385,929218,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99597335,14385919355,7897864,62983348⟩,⟨402665,6660697,46141800,42250700,132287565,23221121⟩,9,6,⟨⟨3330472,2298025,55556,935387,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99659957,14382965511,6170880,65476141⟩,⟨340043,6726163,45974000,35805800,133026313,25625734⟩,6,6,⟨⟨3921858,2706082,33038,972405,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_101_50 : Routed ((contacts3_101.drop 50).take 8) [] :=
  routed_complete (es := extra3_101_50) check3_101_50 (by decide +kernel) (by rfl)

private def cert3_101_58 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_101_58 : batchCheck ((contacts3_101.drop 58).take 6) cert3_101_58 = true := by decide +kernel
private def extra3_101_58 : List ExtraCert := [
  .light ⟨⟨100000000,99549591,14388160112,9197317,61081719⟩,⟨450409,6605997,46141800,65179700,132287565,22668232⟩,9,3,⟨⟨3330472,2497854,56928,951782,1060661⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift25,listShift25_entry⟩,
  .light ⟨⟨100000000,99611787,14385214613,7883797,63976055⟩,⟨388213,6671355,46141800,42250700,132287565,23232981⟩,9,6,⟨⟨3330472,2298025,55099,935615,1060661⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99674527,14382258361,6110598,66426073⟩,⟨325473,6736763,45974000,33379100,133026313,25638774⟩,6,6,⟨⟨3921858,2706082,32545,972651,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99626264,14384509336,7862644,64962441⟩,⟨373736,6681989,46141800,42250700,132287565,23244893⟩,9,3,⟨⟨3330472,2298025,54642,935844,1060661⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99689123,14381550669,6040320,67366784⟩,⟨310877,6747337,45974000,26471400,133026313,28084107⟩,6,6,⟨⟨3921858,3466922,32052,983241,1040833⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99640766,14383803524,7834315,65942415⟩,⟨359234,6692598,46141800,33379100,132287565,23668363⟩,9,3,⟨⟨3330472,2431244,54184,948566,1060661⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨listShift4,listShift4_entry⟩]
private theorem part3_101_58 : Routed ((contacts3_101.drop 58).take 6) [] :=
  routed_complete (es := extra3_101_58) check3_101_58 (by decide +kernel) (by rfl)

theorem list3_101 : Routed contacts3_101 left3_101 :=
  (routed_append part3_101_0 (routed_append part3_101_22 (routed_append part3_101_38 (routed_append part3_101_50 part3_101_58))))

private def cert3_102_0 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .direct 1733000000 106250445 63919614 [(4,4,1093)],
  .direct 1733000000 161182875 70157244 [(2,4,1359)],
  .direct 1733000000 197835048 64696226 [(2,2,1629)],
  .direct 1733000000 239600427 59453948 [],
  .direct 1733000000 280053188 51451469 [],
  .direct 1733000000 320979996 39511495 [],
  .direct 1733000000 (-17806707) 82400923 [],
  .direct 1733000000 2324916 71075344 [],
  .direct 1733000000 47396336 75185453 []]
private theorem check3_102_0 : batchCheck ((contacts3_102.drop 0).take 14) cert3_102_0 = true := by decide +kernel
private def extra3_102_0 : List ExtraCert := [
  .light ⟨⟨100000000,99703745,14380842431,5959649,68297881⟩,⟨296255,6757882,45974000,18996800,133026313,28095552⟩,6,3,⟨⟨3921858,3466922,31559,983488,1040833⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow6,shiftRow6_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99718393,14380133647,5868111,69218892⟩,⟨281607,6768400,46033000,14359400,133205668,28279365⟩,6,3,⟨⟨3921858,3529672,31066,983878,1040833⟩,3,[0, 3, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨listShift15,listShift15_entry⟩ ⟨listShift5,listShift5_entry⟩,
  .light ⟨⟨100000000,99733067,14379424315,5765142,70129254⟩,⟨266933,6778887,45831300,9977900,137021896,29021324⟩,3,3,⟨⟨4807123,4249496,17334,991305,1020621⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift44,listShift44_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .pair ⟨3,3,1,0,[(2,32)],1000000000,1131445440000000000,70715340000000000,1,786225595,838394806,1733000000,408662170,[]⟩,
  .pair ⟨3,1,-1,4,[(2,34),(4,1)],1000000000,4537567650000000000,129644790000000000,1,721753742,811137027,1733000000,353215990,[]⟩]
private theorem part3_102_0 : Routed ((contacts3_102.drop 0).take 14) [] :=
  routed_complete (es := extra3_102_0) check3_102_0 (by decide +kernel) (by rfl)

private def cert3_102_14 : List RowCert := [
  .direct 1733000000 86617855 74817668 [],
  .direct 1733000000 127344032 73840524 [],
  .direct 1733000000 167801694 71437294 [],
  .direct 1733000000 208427333 67571744 [],
  .direct 1733000000 249114024 61925016 [],
  .direct 1733000000 289890260 53909858 [],
  .direct 1733000000 330750481 42158412 [],
  .direct 1733000000 (-104877544) 87593448 [(2,3,1324)],
  .direct 1733000000 (-112170469) 62765944 [],
  .direct 1733000000 (-63093034) 71694704 [],
  .direct 1733000000 (-24685513) 74577707 [],
  .direct 1733000000 15896402 76966436 [],
  .direct 1733000000 56129270 78025937 [],
  .direct 1733000000 96529589 77927904 [],
  .direct 1733000000 136990153 76629306 [],
  .direct 1733000000 177535472 74048769 [],
  .direct 1733000000 218161601 70022749 [],
  .direct 1733000000 258870949 64254896 [],
  .direct 1733000000 299664556 56181807 [],
  .direct 1733000000 340543846 44528617 [],
  .direct 1733000000 (-137209234) 64569420 [],
  .direct 1733000000 (-94685055) 70783806 [],
  .direct 1733000000 (-54981058) 75271648 [],
  .direct 1733000000 (-14746534) 78420348 []]
private theorem check3_102_14 : batchCheck ((contacts3_102.drop 14).take 24) cert3_102_14 = true := by decide +kernel
private def extra3_102_14 : List ExtraCert := [
  ]
private theorem part3_102_14 : Routed ((contacts3_102.drop 14).take 24) [] :=
  routed_complete (es := extra3_102_14) check3_102_14 (by decide +kernel) (by rfl)

private def cert3_102_38 : List RowCert := [
  .direct 1733000000 25488107 80351337 [],
  .direct 1733000000 65813601 81134475 [],
  .direct 1733000000 106215127 80786680 [],
  .direct 1733000000 146696747 79274329 [],
  .direct 1733000000 187259064 76508833 [],
  .direct 1733000000 227903401 72324956 [],
  .direct 1733000000 268630995 66430891 [],
  .direct 1733000000 309443168 58281316 [],
  .direct 1733000000 350341292 46672496 [],
  .direct 1733000000 (-125251698) 69629044 [],
  .direct 1733000000 (-85437327) 75178974 [],
  .direct 1733000000 (-45298174) 79185912 [],
  .direct 1733000000 (-5115816) 81946876 [],
  .direct 1733000000 35147696 83558833 [],
  .direct 1733000000 75488152 84073236 [],
  .direct 1733000000 115907444 83493144 [],
  .direct 1733000000 156406575 81777412 [],
  .direct 1733000000 196986739 78832668 [],
  .direct 1733000000 237649153 74492191 [],
  .direct 1733000000 278395089 68467224 [],
  .direct 1733000000 319225873 60226276 [],
  .direct 1733000000 360142889 48619604 [],
  .direct 1733000000 (-115882351) 74391545 [],
  .direct 1733000000 (-75798237) 79278190 []]
private theorem check3_102_38 : batchCheck ((contacts3_102.drop 38).take 24) cert3_102_38 = true := by decide +kernel
private def extra3_102_38 : List ExtraCert := [
  ]
private theorem part3_102_38 : Routed ((contacts3_102.drop 38).take 24) [] :=
  routed_complete (es := extra3_102_38) check3_102_38 (by decide +kernel) (by rfl)

private def cert3_102_62 : List RowCert := [
  .direct 1733000000 (-35674153) 82864678 [],
  .direct 1733000000 4529298 85275729 []]
private theorem check3_102_62 : batchCheck ((contacts3_102.drop 62).take 2) cert3_102_62 = true := by decide +kernel
private def extra3_102_62 : List ExtraCert := [
  ]
private theorem part3_102_62 : Routed ((contacts3_102.drop 62).take 2) [] :=
  routed_complete (es := extra3_102_62) check3_102_62 (by decide +kernel) (by rfl)

theorem list3_102 : Routed contacts3_102 left3_102 :=
  (routed_append part3_102_0 (routed_append part3_102_14 (routed_append part3_102_38 part3_102_62)))

end Halfspace.Two.Test
