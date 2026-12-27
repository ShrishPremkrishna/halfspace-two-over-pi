import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert3_105_0 : List RowCert := [
  .direct 1733000000 468237962 61127218 [],
  .direct 1733000000 151336264 112204976 [],
  .direct 1733000000 191886022 110376468 [],
  .direct 1733000000 232517324 107633796 [],
  .direct 1733000000 273231401 103889230 [],
  .direct 1733000000 314029535 99012432 [],
  .direct 1733000000 354913065 92806531 [],
  .direct 1733000000 395883387 84959684 [],
  .direct 1733000000 436941965 74933277 [],
  .direct 1733000000 478090335 61641482 [],
  .direct 1733000000 161043566 114008868 [],
  .direct 1733000000 201611069 112022671 [],
  .direct 1733000000 242260360 109126273 [],
  .direct 1733000000 282992681 105229270 [],
  .direct 1733000000 323809323 100198325 [],
  .direct 1733000000 364711635 93832727 [],
  .direct 1733000000 405701026 85814938 [],
  .direct 1733000000 446778972 75596225 [],
  .direct 1733000000 487947021 62067536 [],
  .direct 1733000000 211340043 113603763 [],
  .direct 1733000000 252007375 110555577 [],
  .direct 1733000000 292757991 106507114 [],
  .direct 1733000000 333593196 101321945 [],
  .direct 1733000000 374514347 94795276 []]
private theorem check3_105_0 : batchCheck ((contacts3_105.drop 0).take 24) cert3_105_0 = true := by decide +kernel
private def extra3_105_0 : List ExtraCert := [
  ]
private theorem part3_105_0 : Routed ((contacts3_105.drop 0).take 24) [] :=
  routed_complete (es := extra3_105_0) check3_105_0 (by decide +kernel) (by rfl)

private def cert3_105_24 : List RowCert := [
  .direct 1733000000 415522866 86603316 [],
  .direct 1733000000 456620240 76185896 [(4,4,1186)],
  .direct 1733000000 497808034 62406896 [],
  .direct 1733000000 221072955 115122300 [],
  .direct 1733000000 261758378 111923994 [],
  .direct 1733000000 302527344 107724831 [],
  .direct 1733000000 343381166 102385189 [],
  .direct 1733000000 384321213 95695927 [],
  .direct 1733000000 425348919 87326434 [],
  .direct 1733000000 466465783 76703752 [(4,4,1493)],
  .direct 1733000000 507673386 62660680 [(3,4,1478)],
  .direct 1733000000 271513381 113233602 [],
  .direct 1733000000 312300750 108884299 [],
  .direct 1733000000 353173244 103389764 [],
  .direct 1733000000 394132245 96536242 [],
  .direct 1733000000 435179197 87985706 [(4,4,1008)],
  .direct 1733000000 476315614 77151007 [(4,4,1961)],
  .other,
  .direct 1733000000 281272394 114486287 [],
  .direct 1733000000 322078219 109987218 [],
  .direct 1733000000 362969442 104337213 [],
  .direct 1733000000 403947454 97317614 []]
private theorem check3_105_24 : batchCheck ((contacts3_105.drop 24).take 22) cert3_105_24 = true := by decide +kernel
private def extra3_105_24 : List ExtraCert := [
  .light ⟨⟨100000000,99554409,14588412890,6254967,57778665⟩,⟨445591,6540256,46329000,65179700,130705776,25587895⟩,6,6,⟨⟨3946918,2723373,36133,971437,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_105_24 : Routed ((contacts3_105.drop 24).take 22) [] :=
  routed_complete (es := extra3_105_24) check3_105_24 (by decide +kernel) (by rfl)

private def cert3_105_46 : List RowCert := [
  .direct 1733000000 445013713 88582365 [(4,4,1234)],
  .direct 1733000000 486169745 77528655 [(3,4,1068),(4,4,2763)],
  .other,
  .direct 1733000000 331859764 111035133 [],
  .direct 1733000000 372769771 105228923 [],
  .direct 1733000000 413766853 98041280 [],
  .direct 1733000000 454852479 89117473 [(4,4,1558)],
  .direct 1733000000 496028190 77837476 [(3,4,1876),(4,4,4470)],
  .other,
  .direct 1733000000 341645395 112029447 [],
  .direct 1733000000 382574243 106066149 [],
  .direct 1733000000 423590453 98708341 [(4,4,1019)],
  .direct 1733000000 464695507 89591939 [(4,4,2059)],
  .other,
  .other,
  .direct 1733000000 392382869 106850018 []]
private theorem check3_105_46 : batchCheck ((contacts3_105.drop 46).take 16) cert3_105_46 = true := by decide +kernel
private def extra3_105_46 : List ExtraCert := [
  .light ⟨⟨100000000,99568394,14587719622,6264260,58778340⟩,⟨431606,6550803,46329000,65179700,130705776,25600623⟩,6,6,⟨⟨3946918,2723373,35652,971677,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99582402,14587025846,6265152,59770341⟩,⟨417598,6561330,46329000,65179700,130705776,25613405⟩,6,6,⟨⟨3946918,2723373,35171,971918,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99536113,14589231383,7771587,58126009⟩,⟨463887,6508042,46329000,65179700,130705776,23288382⟩,9,6,⟨⟨3350968,2312167,56514,936339,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99596434,14586331562,6257609,60754632⟩,⟨403566,6571836,46329000,65179700,130705776,25626133⟩,6,6,⟨⟨3946918,2723373,34690,972158,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_105_46 : Routed ((contacts3_105.drop 46).take 16) [] :=
  routed_complete (es := extra3_105_46) check3_105_46 (by decide +kernel) (by rfl)

private def cert3_105_62 : List RowCert := [
  .direct 1733000000 433418267 99319766 [(4,4,1246)],
  .direct 1733000000 474542810 90006526 [(3,4,1126),(4,4,2937)]]
private theorem check3_105_62 : batchCheck ((contacts3_105.drop 62).take 2) cert3_105_62 = true := by decide +kernel
private def extra3_105_62 : List ExtraCert := [
  ]
private theorem part3_105_62 : Routed ((contacts3_105.drop 62).take 2) [] :=
  routed_complete (es := extra3_105_62) check3_105_62 (by decide +kernel) (by rfl)

theorem list3_105 : Routed contacts3_105 left3_105 :=
  (routed_append part3_105_0 (routed_append part3_105_24 (routed_append part3_105_46 part3_105_62)))

private def cert3_106_0 : List RowCert := [
  .other,
  .other,
  .direct 1733000000 402195662 107581542 [],
  .direct 1733000000 443250306 99876405 [(4,4,1572)],
  .direct 1733000000 484394401 90361863 [(3,4,2058),(4,4,4886)],
  .other,
  .other,
  .direct 1733000000 453086583 100378999 [(4,4,2075)],
  .other,
  .other]
private theorem check3_106_0 : batchCheck ((contacts3_106.drop 0).take 10) cert3_106_0 = true := by decide +kernel
private def extra3_106_0 : List ExtraCert := [
  .light ⟨⟨100000000,99550060,14588538854,7789871,59133620⟩,⟨449940,6518566,46329000,65179700,130705776,23299991⟩,9,6,⟨⟨3350968,2312167,56068,936562,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99610489,14585636767,6241564,61731152⟩,⟨389511,6582320,46329000,35805800,130705776,25638862⟩,6,6,⟨⟨3946918,2723373,34210,972398,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99564031,14587845821,7801429,60135225⟩,⟨435969,6529071,46329000,65179700,130705776,23311599⟩,9,6,⟨⟨3350968,2312167,55622,936785,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99624569,14584941459,6216913,62699798⟩,⟨375431,6592784,46033000,35805800,133205668,25651644⟩,6,6,⟨⟨3946918,2723373,33729,972639,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99517881,14590048758,9022137,58208880⟩,⟨482119,6475975,46141800,65179700,132287565,15458190⟩,9,6,⟨⟨3350968,2268605,56961,931013,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99578024,14587152281,7806261,61130829⟩,⟨421976,6539555,46141800,65179700,132287565,23323208⟩,9,6,⟨⟨3350968,2312167,55176,937008,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_106_0 : Routed ((contacts3_106.drop 0).take 10) [] :=
  routed_complete (es := extra3_106_0) check3_106_0 (by decide +kernel) (by rfl)

private def cert3_106_10 : List RowCert := [
  .other,
  .direct 1733000000 462927111 100828184 [(4,4,2951)],
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_106_10 : batchCheck ((contacts3_106.drop 10).take 8) cert3_106_10 = true := by decide +kernel
private def extra3_106_10 : List ExtraCert := [
  .light ⟨⟨100000000,99638672,14584245638,6183515,63660430⟩,⟨361328,6603225,46033000,35805800,133205668,25664372⟩,6,6,⟨⟨3946918,2723373,33248,972879,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99531790,14589356963,9047108,59222130⟩,⟨468210,6486474,46141800,65179700,132287565,15468338⟩,9,6,⟨⟨3350968,2268605,56514,931236,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99592041,14586458234,7804349,62120412⟩,⟨407959,6550018,46141800,57296700,132287565,23334817⟩,9,6,⟨⟨3350968,2312167,54730,937231,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift10,listShift10_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99652800,14583549301,6141188,64612870⟩,⟨347200,6613643,45974000,35805800,133026313,25677101⟩,6,6,⟨⟨3946918,2723373,32768,973119,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99545723,14588664666,9066303,60230321⟩,⟨454277,6496955,46141800,65179700,132287565,15478485⟩,9,6,⟨⟨3350968,2268605,56068,931459,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99606082,14585763677,7795660,63103948⟩,⟨393918,6560461,46141800,42250700,132287565,23346425⟩,9,6,⟨⟨3350968,2312167,54284,937454,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99666952,14582852447,6089707,65556895⟩,⟨333048,6624038,45974000,35805800,133026313,25689883⟩,6,6,⟨⟨3946918,2723373,32287,973360,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_106_10 : Routed ((contacts3_106.drop 10).take 8) [] :=
  routed_complete (es := extra3_106_10) check3_106_10 (by decide +kernel) (by rfl)

private def cert3_106_18 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_106_18 : batchCheck ((contacts3_106.drop 18).take 8) cert3_106_18 = true := by decide +kernel
private def extra3_106_18 : List ExtraCert := [
  .light ⟨⟨100000000,99559679,14587971866,9079733,61233465⟩,⟨440321,6507417,46141800,65179700,132287565,22765785⟩,9,3,⟨⟨3350968,2513226,55622,953324,1059853⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift25,listShift25_entry⟩,
  .light ⟨⟨100000000,99620147,14585068610,7780140,64081380⟩,⟨379853,6570883,46141800,42250700,132287565,23358034⟩,9,6,⟨⟨3350968,2312167,53838,937677,1059853⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99681128,14582155074,6028797,66492232⟩,⟨318872,6634408,45974000,33379100,133026313,25702611⟩,6,6,⟨⟨3946918,2723373,31806,973600,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99634236,14584373029,7757718,65052646⟩,⟨365764,6581283,46141800,42250700,132287565,23369695⟩,9,3,⟨⟨3350968,2312167,53391,937901,1059853⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99695328,14581457180,5958128,67418554⟩,⟨304672,6644753,45974000,26471400,133026313,28118558⟩,6,6,⟨⟨3946918,3489075,31326,983665,1040285⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99648348,14583676935,7728305,66017653⟩,⟨351652,6591660,46141800,33379100,132287565,23772978⟩,9,3,⟨⟨3350968,2446206,52945,950229,1059853⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨listShift4,listShift4_entry⟩,
  .light ⟨⟨100000000,99709554,14580758764,5877306,68335469⟩,⟨290446,6655074,45974000,18996800,133026313,28129684⟩,6,3,⟨⟨3946918,3489075,30845,983905,1040285⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow6,shiftRow6_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99723804,14580059825,5785862,69242510⟩,⟨276196,6665369,46033000,14359400,133205668,28312852⟩,6,3,⟨⟨3946918,3552226,30364,984279,1040285⟩,3,[0, 3, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨listShift15,listShift15_entry⟩ ⟨listShift5,listShift5_entry⟩]
private theorem part3_106_18 : Routed ((contacts3_106.drop 18).take 8) [] :=
  routed_complete (es := extra3_106_18) check3_106_18 (by decide +kernel) (by rfl)

private def cert3_106_26 : List RowCert := [
  .other,
  .direct 1900000000 216236457 73337486 [(4,0,6187),(3,4,3340),(4,4,18729)],
  .direct 1800000000 230117091 55524579 [(2,0,3296),(4,0,1289),(2,3,1736),(2,4,9035),(3,4,1106),(4,4,7913)],
  .direct 1800000000 278032861 49705278 [(2,0,1730),(2,2,10235),(2,3,1056),(2,4,7624),(4,4,7886)],
  .direct 1800000000 316042692 37672120 [(2,2,8315),(2,4,7338)],
  .direct 1733000000 36289345 65891959 [],
  .direct 1733000000 88220250 74028657 [],
  .direct 1733000000 124985292 71328670 [],
  .direct 1733000000 165757077 69305800 [],
  .direct 1733000000 205577481 65451230 [],
  .direct 1733000000 245748667 59891839 [],
  .direct 1733000000 285927879 51974247 [],
  .direct 1733000000 326208041 40292812 [],
  .direct 1733000000 (-65925892) 91623268 [],
  .direct 1733000000 (-71583354) 64065652 [],
  .direct 1733000000 (-22193437) 73331670 [],
  .direct 1733000000 15349764 74520093 [],
  .direct 1733000000 55572560 75787109 [],
  .direct 1733000000 95284569 75674959 [],
  .direct 1733000000 135206886 74416322 [],
  .direct 1733000000 175174940 71888776 [],
  .direct 1733000000 215228635 67935114 []]
private theorem check3_106_26 : batchCheck ((contacts3_106.drop 26).take 22) cert3_106_26 = true := by decide +kernel
private def extra3_106_26 : List ExtraCert := [
  .light ⟨⟨100000000,99738078,14579360359,5683240,70139125⟩,⟨261922,6675636,45831300,9977900,137021896,29038098⟩,3,3,⟨⟨4839064,4277732,16967,991492,1020342⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift44,listShift44_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩]
private theorem part3_106_26 : Routed ((contacts3_106.drop 26).take 22) [] :=
  routed_complete (es := extra3_106_26) check3_106_26 (by decide +kernel) (by rfl)

private def cert3_106_48 : List RowCert := [
  .direct 1733000000 255359906 62260358 [],
  .direct 1733000000 295572184 54298762 [],
  .direct 1733000000 335866184 42754902 [],
  .direct 1733000000 (-126201345) 65283548 [],
  .direct 1733000000 (-94772756) 68241827 [],
  .direct 1733000000 (-53822937) 73081374 [],
  .direct 1733000000 (-14465583) 76155165 [],
  .direct 1733000000 25271783 78084434 [],
  .direct 1733000000 65024431 78873414 [],
  .direct 1733000000 104863963 78547333 [],
  .direct 1733000000 144777335 77074089 [],
  .direct 1733000000 184768521 74366501 [],
  .direct 1733000000 224838036 70261501 [],
  .direct 1733000000 264987178 64469375 [],
  .direct 1733000000 305217134 56445657 [],
  .direct 1733000000 345529181 44976162 []]
private theorem check3_106_48 : batchCheck ((contacts3_106.drop 48).take 16) cert3_106_48 = true := by decide +kernel
private def extra3_106_48 : List ExtraCert := [
  ]
private theorem part3_106_48 : Routed ((contacts3_106.drop 48).take 16) [] :=
  routed_complete (es := extra3_106_48) check3_106_48 (by decide +kernel) (by rfl)

theorem list3_106 : Routed contacts3_106 left3_106 :=
  (routed_append part3_106_0 (routed_append part3_106_10 (routed_append part3_106_18 (routed_append part3_106_26 part3_106_48))))

end Halfspace.Two.Test
