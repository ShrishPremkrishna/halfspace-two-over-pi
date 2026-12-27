import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert3_093_0 : List RowCert := [
  .direct 1733000000 476452429 80221751 [(4,4,2320)],
  .other,
  .direct 1733000000 315281507 114351941 [],
  .direct 1733000000 357993088 108570790 [],
  .direct 1733000000 400804077 101316708 [],
  .direct 1733000000 443716314 92217322 [(4,4,1399)],
  .direct 1733000000 486731741 80619774 [(3,4,1351),(4,4,3434)],
  .other,
  .direct 1733000000 325478057 115488137 [],
  .direct 1733000000 368211002 109535270 [],
  .direct 1733000000 411043711 102096563 [],
  .direct 1733000000 453978040 92789854 [(4,4,1800)],
  .other,
  .other,
  .direct 1733000000 378433603 110440352 [],
  .direct 1733000000 421288104 102814787 [(4,4,1140)]]
private theorem check3_093_0 : batchCheck ((contacts3_093.drop 0).take 16) cert3_093_0 = true := by decide +kernel
private def extra3_093_0 : List ExtraCert := [
  .light ⟨⟨100000000,99538097,13988278066,6479150,58194199⟩,⟨461903,6861766,46329000,65179700,130705776,25392525⟩,6,6,⟨⟨3871251,2671163,38262,968532,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99553307,13987554607,6487339,59235901⟩,⟨446693,6873054,46329000,65179700,130705776,25406292⟩,6,6,⟨⟨3871251,2671163,37743,968792,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99502834,13989860452,8054034,57508532⟩,⟨497166,6814490,46329000,78322000,130705776,22893677⟩,9,6,⟨⟨3289098,2269477,60648,929790,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99568544,13986830571,6486313,60269212⟩,⟨431456,6884315,46329000,65179700,130705776,25420059⟩,6,6,⟨⟨3871251,2671163,37223,969052,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_093_0 : Routed ((contacts3_093.drop 0).take 16) [] :=
  routed_complete (es := extra3_093_0) check3_093_0 (by decide +kernel) (by rfl)

private def cert3_093_16 : List RowCert := [
  .direct 1733000000 464244602 93296371 [(4,4,2448)],
  .other,
  .other,
  .direct 1733000000 388660906 111287306 [],
  .direct 1733000000 431537272 103472463 [(4,4,1413)],
  .direct 1733000000 474516015 93737712 [(3,4,1444),(4,4,3687)],
  .other,
  .other,
  .direct 1733000000 441791229 104070537 [(4,4,1816)],
  .other,
  .other]
private theorem check3_093_16 : batchCheck ((contacts3_093.drop 16).take 11) cert3_093_16 = true := by decide +kernel
private def extra3_093_16 : List ExtraCert := [
  .light ⟨⟨100000000,99517970,13989138419,8079995,58565968⟩,⟨482030,6825778,46329000,78322000,130705776,22906141⟩,9,6,⟨⟨3289098,2269477,60167,930030,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99583809,13986105956,6476024,61294087⟩,⟨416191,6895547,46329000,65179700,130705776,25433773⟩,6,6,⟨⟨3871251,2671163,36704,969311,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99533134,13988415814,8098598,59616864⟩,⟨466866,6837042,46329000,64103000,130705776,22918657⟩,9,6,⟨⟨3289098,2269477,59686,930271,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99599103,13985380760,6456383,62310441⟩,⟨400897,6906752,46329000,35805800,130705776,25447540⟩,6,6,⟨⟨3871251,2671163,36185,969571,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99482830,13990718643,9362783,57591293⟩,⟨517170,6778705,46329000,78322000,130705776,15102633⟩,9,6,⟨⟨3289098,2226719,61129,923979,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99548326,13987692636,8109860,60661238⟩,⟨451674,6848280,46232900,64103000,131315459,22931122⟩,9,6,⟨⟨3289098,2269477,59206,930511,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_093_16 : Routed ((contacts3_093.drop 16).take 11) [] :=
  routed_complete (es := extra3_093_16) check3_093_16 (by decide +kernel) (by rfl)

private def cert3_093_27 : List RowCert := [
  .other,
  .direct 1733000000 452049991 104609830 [(4,4,2468)],
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_093_27 : batchCheck ((contacts3_093.drop 27).take 8) cert3_093_27 = true := by decide +kernel
private def extra3_093_27 : List ExtraCert := [
  .light ⟨⟨100000000,99614425,13984654980,6427259,63318145⟩,⟨385575,6917926,46033000,35805800,133205668,25461307⟩,6,6,⟨⟨3871251,2671163,35665,969831,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99497922,13989997453,9395337,58654119⟩,⟨502078,6789968,46232900,78322000,131315459,15113528⟩,9,6,⟨⟨3289098,2226719,60648,924219,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99563545,13986968882,8113777,61699089⟩,⟨436455,6859491,46232900,64103000,131315459,22943586⟩,9,6,⟨⟨3289098,2269477,58725,930751,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99629775,13983928616,6388476,64317025⟩,⟨370225,6929071,45974000,35805800,133026313,25475021⟩,6,6,⟨⟨3871251,2671163,35146,970090,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99513041,13989275696,9421578,59711441⟩,⟨486959,6801206,46232900,64103000,131315459,15124469⟩,9,6,⟨⟨3289098,2226719,60167,924460,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99578792,13986244551,8110324,62730394⟩,⟨421208,6870674,46232900,57296700,131315459,22956102⟩,9,6,⟨⟨3289098,2269477,58244,930992,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift10,listShift10_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99645154,13983201664,6339810,65306862⟩,⟨354846,6940184,45974000,35805800,133026313,25488788⟩,6,6,⟨⟨3871251,2671163,34627,970350,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_093_27 : Routed ((contacts3_093.drop 27).take 8) [] :=
  routed_complete (es := extra3_093_27) check3_093_27 (by decide +kernel) (by rfl)

private def cert3_093_35 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_093_35 : batchCheck ((contacts3_093.drop 35).take 8) cert3_093_35 = true := by decide +kernel
private def extra3_093_35 : List ExtraCert := [
  .light ⟨⟨100000000,99528187,13988553368,9441530,60763290⟩,⟨471813,6812418,46232900,64103000,131315459,22461373⟩,9,3,⟨⟨3289098,2466823,59686,948490,1062343⟩,3,[0, 3, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨listShift25,listShift25_entry⟩,
  .light ⟨⟨100000000,99594067,13985519641,8099456,63755112⟩,⟨405933,6881829,46232900,42250700,131315459,22968567⟩,9,6,⟨⟨3289098,2269477,57764,931232,1062343⟩,3,[0, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99660561,13982474123,6280985,66287381⟩,⟨339439,6951266,45974000,33379100,133026313,25502555⟩,6,6,⟨⟨3871251,2671163,34107,970610,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99609371,13984794149,8081108,64773181⟩,⟨390629,6892956,46232900,42250700,131315459,22981031⟩,9,3,⟨⟨3289098,2269477,57283,931472,1062343⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99675998,13981745991,6211661,67258246⟩,⟨324002,6962315,45974000,26471400,133026313,28011339⟩,6,6,⟨⟨3871251,3422185,33588,982335,1041977⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99624702,13984068074,8055193,65784516⟩,⟨375298,6904052,46232900,33379100,131315459,25200518⟩,9,3,⟨⟨3289098,2601676,56802,957366,1062343⟩,3,[0, 3, 9]⟩⟩ ⟨listShift17,listShift17_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨listShift6,listShift6_entry⟩,
  .light ⟨⟨100000000,99691464,13981017265,6131435,68219057⟩,⟨308536,6973331,45974000,18996800,133026313,28023373⟩,6,3,⟨⟨3871251,3422185,33068,982595,1041977⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow6,shiftRow6_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99706959,13980287943,6039821,69169331⟩,⟨293041,6984312,46033000,14359400,133205668,28208697⟩,6,3,⟨⟨3871251,3484125,32549,983022,1041977⟩,3,[0, 3, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨listShift15,listShift15_entry⟩ ⟨listShift5,listShift5_entry⟩]
private theorem part3_093_35 : Routed ((contacts3_093.drop 35).take 8) [] :=
  routed_complete (es := extra3_093_35) check3_093_35 (by decide +kernel) (by rfl)

private def cert3_093_43 : List RowCert := [
  .other,
  .other,
  .other,
  .direct 1733000000 123332931 79963727 [(4,4,1261)],
  .direct 1733000000 149012809 68722834 [(2,4,1349)],
  .direct 1733000000 195188730 66920887 [(2,2,1672)],
  .direct 1733000000 235835458 61011833 [],
  .direct 1733000000 278119259 52910393 [],
  .direct 1733000000 320067772 40707495 [],
  .direct 1733000000 (-66336290) 55833370 [],
  .direct 1733000000 1010842 77141854 [],
  .direct 1733000000 36484981 75398559 [],
  .direct 1733000000 79425570 76461748 [],
  .direct 1733000000 120694265 75454654 [],
  .direct 1733000000 162475187 73188685 [],
  .direct 1733000000 204240906 69349582 [],
  .direct 1733000000 246122888 63647313 [],
  .direct 1733000000 288090266 55475814 []]
private theorem check3_093_43 : batchCheck ((contacts3_093.drop 43).take 18) cert3_093_43 = true := by decide +kernel
private def extra3_093_43 : List ExtraCert := [
  .light ⟨⟨100000000,99722483,13979558024,5936239,70108491⟩,⟨277517,6995258,45831300,10130400,137021896,28986102⟩,3,3,⟨⟨4742595,4192453,18109,990910,1021204⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift43,listShift43_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .pair ⟨3,3,-1,6,[(2,31),(6,1)],1000000000,575682627042253521,0,8290224702012470,707106782,805609474,1733000000,276974627,[]⟩,
  .pair ⟨3,1,1,2,[(2,34)],1000000000,2298776276417910447,69659887164179104,49628734646253884,748412938,821802169,1733000000,417435922,[]⟩]
private theorem part3_093_43 : Routed ((contacts3_093.drop 43).take 18) [] :=
  routed_complete (es := extra3_093_43) check3_093_43 (by decide +kernel) (by rfl)

private def cert3_093_61 : List RowCert := [
  .direct 1733000000 330152770 43415314 [],
  .direct 1733000000 (-106665556) 71492465 [(2,2,1105)],
  .direct 1733000000 (-78659410) 70437120 []]
private theorem check3_093_61 : batchCheck ((contacts3_093.drop 61).take 3) cert3_093_61 = true := by decide +kernel
private def extra3_093_61 : List ExtraCert := [
  ]
private theorem part3_093_61 : Routed ((contacts3_093.drop 61).take 3) [] :=
  routed_complete (es := extra3_093_61) check3_093_61 (by decide +kernel) (by rfl)

theorem list3_093 : Routed contacts3_093 left3_093 :=
  (routed_append part3_093_0 (routed_append part3_093_16 (routed_append part3_093_27 (routed_append part3_093_35 (routed_append part3_093_43 part3_093_61)))))

private def cert3_094_0 : List RowCert := [
  .direct 1733000000 (-34860662) 75454488 [],
  .direct 1733000000 6019401 78009868 [],
  .direct 1733000000 47577033 79422085 [],
  .direct 1733000000 89098340 79553230 [],
  .direct 1733000000 130731756 78413153 [],
  .direct 1733000000 172447483 75919622 [],
  .direct 1733000000 214253664 71906796 [],
  .direct 1733000000 256150256 66070580 [],
  .direct 1733000000 298139117 57828049 [],
  .direct 1733000000 340221762 45856424 [],
  .direct 1733000000 (-108468617) 70543400 [],
  .direct 1733000000 (-66590989) 75689216 [],
  .direct 1733000000 (-25386259) 79326074 [],
  .direct 1733000000 16022729 81630989 [],
  .direct 1733000000 57495310 82700738 [],
  .direct 1733000000 99057049 82561865 [],
  .direct 1733000000 140704872 81188206 [],
  .direct 1733000000 182440943 78492647 [],
  .direct 1733000000 224266508 74307256 [],
  .direct 1733000000 266183061 68331375 [],
  .direct 1733000000 308192131 59999976 [],
  .direct 1733000000 350295322 48061715 [],
  .direct 1733000000 (-139609037) 69260360 [],
  .direct 1733000000 (-97991346) 75273991 []]
private theorem check3_094_0 : batchCheck ((contacts3_094.drop 0).take 24) cert3_094_0 = true := by decide +kernel
private def extra3_094_0 : List ExtraCert := [
  ]
private theorem part3_094_0 : Routed ((contacts3_094.drop 0).take 24) [] :=
  routed_complete (es := extra3_094_0) check3_094_0 (by decide +kernel) (by rfl)

private def cert3_094_24 : List RowCert := [
  .direct 1733000000 (-56800820) 79877161 [],
  .direct 1733000000 (-15467173) 83073163 [],
  .direct 1733000000 25941599 85026137 [],
  .direct 1733000000 67436025 85799560 [],
  .direct 1733000000 109016002 85406963 [],
  .direct 1733000000 150683045 83811763 [],
  .direct 1733000000 192438476 80921274 [],
  .direct 1733000000 234283716 76565198 [],
  .direct 1733000000 276220239 70445363 [],
  .direct 1733000000 318249592 62010113 [],
  .direct 1733000000 360373394 50062051 [],
  .direct 1733000000 (-129278292) 74071494 [],
  .direct 1733000000 (-88174130) 79706219 [],
  .direct 1733000000 (-46904743) 83795060 [],
  .direct 1733000000 (-5560834) 86605198 [],
  .direct 1733000000 35867431 88236085 [],
  .direct 1733000000 77380322 88735552 [],
  .direct 1733000000 118979217 88104196 [],
  .direct 1733000000 160665416 86297544 [],
  .direct 1733000000 202440287 83217905 [],
  .direct 1733000000 244305257 78692692 [],
  .direct 1733000000 286261813 72425151 [],
  .direct 1733000000 328311514 63873452 [],
  .direct 1733000000 370455993 51880777 []]
private theorem check3_094_24 : batchCheck ((contacts3_094.drop 24).take 24) cert3_094_24 = true := by decide +kernel
private def extra3_094_24 : List ExtraCert := [
  ]
private theorem part3_094_24 : Routed ((contacts3_094.drop 24).take 24) [] :=
  routed_complete (es := extra3_094_24) check3_094_24 (by decide +kernel) (by rfl)

private def cert3_094_48 : List RowCert := [
  .direct 1733000000 (-119511517) 78834408 [],
  .direct 1733000000 (-78291254) 83823577 [],
  .direct 1733000000 (-37012393) 87487291 [],
  .direct 1733000000 4350580 89945594 [],
  .direct 1733000000 45797174 91280645 [],
  .direct 1733000000 87328762 91524111 [],
  .direct 1733000000 128946600 90666622 [],
  .direct 1733000000 170652015 88656951 [],
  .direct 1733000000 212446384 85392998 [],
  .direct 1733000000 254331143 80699842 [],
  .direct 1733000000 296307794 74281232 [],
  .direct 1733000000 338377908 65602223 [],
  .direct 1733000000 380543132 53536048 [],
  .direct 1733000000 (-109621067) 83158219 [],
  .direct 1733000000 (-68413850) 87702374 [],
  .direct 1733000000 (-27115147) 90977714 []]
private theorem check3_094_48 : batchCheck ((contacts3_094.drop 48).take 16) cert3_094_48 = true := by decide +kernel
private def extra3_094_48 : List ExtraCert := [
  ]
private theorem part3_094_48 : Routed ((contacts3_094.drop 48).take 16) [] :=
  routed_complete (es := extra3_094_48) check3_094_48 (by decide +kernel) (by rfl)

theorem list3_094 : Routed contacts3_094 left3_094 :=
  (routed_append part3_094_0 (routed_append part3_094_24 part3_094_48))

end Halfspace.Two.Test
