import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert3_139_0 : List RowCert := [
  .direct 1733000000 377441628 86512009 [],
  .direct 1733000000 414707361 79072799 [],
  .direct 1733000000 452038778 69748688 [],
  .direct 1733000000 489436800 57611309 [],
  .direct 1733000000 200947896 108111746 [],
  .direct 1733000000 237911438 105688992 [],
  .direct 1733000000 274936695 102502172 [],
  .direct 1733000000 312024441 98466861 [],
  .direct 1733000000 349175477 93462057 [],
  .direct 1733000000 386390631 87308856 [],
  .direct 1733000000 423670762 79727853 [],
  .direct 1733000000 461016763 70241912 [],
  .direct 1733000000 498429559 57901861 [],
  .direct 1733000000 209830458 109476321 [],
  .direct 1733000000 246807598 106933328 [],
  .direct 1733000000 283846610 103626759 [],
  .direct 1733000000 320948273 99470266 [],
  .direct 1733000000 358113393 94340448 [],
  .direct 1733000000 395342804 88055044 [],
  .direct 1733000000 432637371 80329307 [],
  .direct 1733000000 469997992 70676105 [(4,4,1196)],
  .direct 1733000000 507425602 58122444 [(3,4,1014)],
  .direct 1733000000 255706797 108129622 [],
  .direct 1733000000 292759596 104704006 []]
private theorem check3_139_0 : batchCheck ((contacts3_139.drop 0).take 24) cert3_139_0 = true := by decide +kernel
private def extra3_139_0 : List ExtraCert := [
  ]
private theorem part3_139_0 : Routed ((contacts3_139.drop 0).take 24) [] :=
  routed_complete (es := extra3_139_0) check3_139_0 (by decide +kernel) (by rfl)

private def cert3_139_24 : List RowCert := [
  .direct 1733000000 329875210 100426417 [],
  .direct 1733000000 367054449 95170941 [],
  .direct 1733000000 404298154 88751731 [],
  .direct 1733000000 441607194 80878221 [],
  .direct 1733000000 478982476 71052191 [(4,4,1519)],
  .direct 1733000000 516424939 58273654 [(3,4,1747)],
  .direct 1733000000 264609041 109279362 [],
  .direct 1733000000 301675662 105735266 [],
  .direct 1733000000 338805261 101336551 [],
  .direct 1733000000 375998655 95954672 [],
  .direct 1733000000 413256689 89399955 [],
  .direct 1733000000 450580240 81375524 [(4,4,1010)],
  .direct 1733000000 487970220 71370930 [(4,4,2028)],
  .other,
  .direct 1733000000 310594813 106721782 [],
  .direct 1733000000 347738432 102201799 [],
  .direct 1733000000 384946016 96692669 [],
  .direct 1733000000 422218416 90000643 [],
  .direct 1733000000 459556517 81822022 [(4,4,1243)],
  .direct 1733000000 496961235 71632929 [(3,4,1186),(4,4,2954)]]
private theorem check3_139_24 : batchCheck ((contacts3_139.drop 24).take 20) cert3_139_24 = true := by decide +kernel
private def extra3_139_24 : List ExtraCert := [
  .light ⟨⟨100000000,99603889,15987847029,5812468,58147100⟩,⟨396111,5906786,46329000,65179700,130705776,25974147⟩,6,6,⟨⟨4118071,2841468,31369,977090,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_139_24 : Routed ((contacts3_139.drop 24).take 20) [] :=
  routed_complete (es := extra3_139_24) check3_139_24 (by decide +kernel) (by rfl)

private def cert3_139_44 : List RowCert := [
  .other,
  .direct 1733000000 319517058 107664690 [],
  .direct 1733000000 356674730 103023192 [],
  .direct 1733000000 393896540 97385865 [],
  .direct 1733000000 431183344 90554623 [],
  .direct 1733000000 468536031 82218406 [(4,4,1584)],
  .other,
  .other,
  .direct 1733000000 365614164 103801673 [],
  .direct 1733000000 402850236 98035102 [],
  .direct 1733000000 440151480 91062627 [(4,4,1019)],
  .direct 1733000000 477518792 82565264 [(4,4,2130)],
  .other,
  .other]
private theorem check3_139_44 : batchCheck ((contacts3_139.drop 44).take 14) cert3_139_44 = true := by decide +kernel
private def extra3_139_44 : List ExtraCert := [
  .light ⟨⟨100000000,99615555,15987214745,5814467,59052362⟩,⟨384445,5915831,46329000,65179700,130705776,25984949⟩,6,6,⟨⟨4118071,2841468,30963,977293,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99577348,15989214074,7153503,57535213⟩,⟨422652,5872378,46329000,65179700,130705776,24037655⟩,9,6,⟨⟨3491068,2408836,49174,948510,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99627238,15986582077,5809583,59951289⟩,⟨372762,5924867,46329000,65179700,130705776,25995698⟩,6,6,⟨⟨4118071,2841468,30558,977495,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99588973,15988582715,7169252,58452904⟩,⟨411027,5881416,46329000,65179700,130705776,24047594⟩,9,6,⟨⟨3491068,2408836,48795,948700,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99638937,15985949023,5797773,60843842⟩,⟨361063,5933891,46329000,65179700,130705776,26006500⟩,6,6,⟨⟨4118071,2841468,30152,977698,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_139_44 : Routed ((contacts3_139.drop 44).take 14) [] :=
  routed_complete (es := extra3_139_44) check3_139_44 (by decide +kernel) (by rfl)

private def cert3_139_58 : List RowCert := [
  .direct 1733000000 374556740 104538102 [],
  .direct 1733000000 411807109 98641142 [],
  .direct 1733000000 449122831 91525303 [(4,4,1253)],
  .direct 1733000000 486504807 82863082 [(3,4,1258),(4,4,3152)],
  .other,
  .other]
private theorem check3_139_58 : batchCheck ((contacts3_139.drop 58).take 6) cert3_139_58 = true := by decide +kernel
private def extra3_139_58 : List ExtraCert := [
  .light ⟨⟨100000000,99600614,15987950974,7179452,59365591⟩,⟨399386,5890443,46329000,65179700,130705776,24057480⟩,9,6,⟨⟨3491068,2408836,48416,948889,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99650652,15985315582,5778970,61729955⟩,⟨349348,5942903,46329000,35805800,130705776,26017302⟩,6,6,⟨⟨4118071,2841468,29746,977901,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_139_58 : Routed ((contacts3_139.drop 58).take 6) [] :=
  routed_complete (es := extra3_139_58) check3_139_58 (by decide +kernel) (by rfl)

theorem list3_139 : Routed contacts3_139 left3_139 :=
  (routed_append part3_139_0 (routed_append part3_139_24 (routed_append part3_139_44 part3_139_58)))

private def cert3_140_0 : List RowCert := [
  .direct 1733000000 420767169 99204667 [],
  .direct 1733000000 458097406 91943214 [(4,4,1595)],
  .other,
  .other,
  .other,
  .direct 1733000000 429730423 99726291 [(4,4,1009)],
  .direct 1733000000 467075213 92316849 [(4,4,2142)],
  .other,
  .other,
  .other,
  .direct 1733000000 476056258 92646624 [(3,4,1238),(4,4,3153)]]
private theorem check3_140_0 : batchCheck ((contacts3_140.drop 0).take 11) cert3_140_0 = true := by decide +kernel
private def extra3_140_0 : List ExtraCert := [
  .light ⟨⟨100000000,99562497,15989948430,8274864,57607494⟩,⟨437503,5847121,46329000,65179700,130705776,24296007⟩,9,6,⟨⟨3491068,2548479,49552,958030,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift4,listShift4_entry⟩,
  .light ⟨⟨100000000,99612271,15987318850,7184106,60273279⟩,⟨387729,5899459,46033000,65179700,133205668,24067419⟩,9,6,⟨⟨3491068,2408836,48037,949079,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99662384,15984681753,5753079,62609534⟩,⟨337616,5951905,46033000,35805800,133205668,26028105⟩,6,6,⟨⟨4118071,2841468,29341,978104,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99574097,15989317610,8295824,58529626⟩,⟨425903,5856139,46033000,65179700,133205668,24305893⟩,9,6,⟨⟨3491068,2548479,49174,958219,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift4,listShift4_entry⟩,
  .light ⟨⟨100000000,99623945,15986686342,7183203,61175959⟩,⟨376055,5908465,46033000,65179700,133205668,24077305⟩,9,6,⟨⟨3491068,2408836,47659,949268,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99674133,15984047536,5719978,63482457⟩,⟨325867,5960895,46033000,35805800,133205668,26038907⟩,6,6,⟨⟨4118071,2841468,28935,978307,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_140_0 : Routed ((contacts3_140.drop 0).take 11) [] :=
  routed_complete (es := extra3_140_0) check3_140_0 (by decide +kernel) (by rfl)

private def cert3_140_11 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_140_11 : batchCheck ((contacts3_140.drop 11).take 8) cert3_140_11 = true := by decide +kernel
private def extra3_140_11 : List ExtraCert := [
  .light ⟨⟨100000000,99585713,15988686408,8311997,59447516⟩,⟨414287,5865147,46033000,65179700,133205668,24315831⟩,9,6,⟨⟨3491068,2548479,48795,958409,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift4,listShift4_entry⟩,
  .light ⟨⟨100000000,99635635,15986053449,7176723,62073612⟩,⟨364365,5917461,45974000,35805800,133026313,24087191⟩,9,6,⟨⟨3491068,2408836,47280,949457,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99685898,15983412929,5679513,64348573⟩,⟨314102,5969872,45974000,35805800,133026313,26049709⟩,6,6,⟨⟨4118071,2841468,28529,978510,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99547685,15990682005,9251254,57535920⟩,⟨452315,5821957,45974000,78322000,133026313,24286120⟩,9,9,⟨⟨3491068,2548479,49931,957841,1054752⟩,3,[0, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift4,listShift4_entry⟩,
  .light ⟨⟨100000000,99597345,15988054826,8323392,60361171⟩,⟨402655,5874145,45974000,65179700,133026313,24325718⟩,9,6,⟨⟨3491068,2548479,48416,958598,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift4,listShift4_entry⟩,
  .light ⟨⟨100000000,99647341,15985420170,7164629,62966202⟩,⟨352659,5926444,45974000,35805800,133026313,24097130⟩,9,6,⟨⟨3491068,2408836,46901,949647,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99697680,15982777931,5631501,65207701⟩,⟨302320,5978837,45974000,35805800,133026313,26060458⟩,6,6,⟨⟨4118071,2841468,28124,978712,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99608994,15987422861,8330013,61270599⟩,⟨391006,5883134,45974000,65179700,133026313,24335656⟩,9,6,⟨⟨3491068,2548479,48037,958788,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift4,listShift4_entry⟩]
private theorem part3_140_11 : Routed ((contacts3_140.drop 11).take 8) [] :=
  routed_complete (es := extra3_140_11) check3_140_11 (by decide +kernel) (by rfl)

private def cert3_140_19 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_140_19 : batchCheck ((contacts3_140.drop 19).take 8) cert3_140_19 = true := by decide +kernel
private def extra3_140_19 : List ExtraCert := [
  .light ⟨⟨100000000,99659064,15984786504,7146873,63853683⟩,⟨340936,5935417,45974000,35805800,133026313,24107016⟩,9,6,⟨⟨3491068,2408836,46522,949836,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99709479,15982142540,5575718,66059620⟩,⟨290521,5987790,45974000,35805800,133026313,26071260⟩,6,6,⟨⟨4118071,2841468,27718,978915,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99620658,15986790513,8331854,62175794⟩,⟨379342,5892110,45974000,35805800,133026313,24345543⟩,9,3,⟨⟨3491068,2548479,47659,958977,1054752⟩,3,[0, 3, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨listShift4,listShift4_entry⟩,
  .light ⟨⟨100000000,99670803,15984152450,7123390,64735992⟩,⟨329197,5944377,45974000,35805800,133026313,24116903⟩,9,6,⟨⟨3491068,2408836,46144,950025,1054752⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99721295,15981506757,5511901,66904064⟩,⟨278705,5996731,45974000,26471400,133026313,28319849⟩,6,6,⟨⟨4118071,3640374,27313,985974,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99682559,15983518007,7094104,65613053⟩,⟨317441,5953326,45974000,35805800,133026313,24126841⟩,9,3,⟨⟨3491068,2408836,45765,950215,1054752⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99733128,15980870580,5439738,67740725⟩,⟨266872,6005658,45974000,23768300,133026313,28329292⟩,6,6,⟨⟨4118071,3640374,26907,986177,1036823⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift14,listShift14_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99694332,15982883173,7058921,66484776⟩,⟨305668,5962264,45974000,33379100,133026313,24136727⟩,9,3,⟨⟨3491068,2408836,45386,950404,1054752⟩,3,[0, 3, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_140_19 : Routed ((contacts3_140.drop 19).take 8) [] :=
  routed_complete (es := extra3_140_19) check3_140_19 (by decide +kernel) (by rfl)

private def cert3_140_27 : List RowCert := [
  .other,
  .other,
  .other]
private theorem check3_140_27 : batchCheck ((contacts3_140.drop 27).take 3) cert3_140_27 = true := by decide +kernel
private def extra3_140_27 : List ExtraCert := [
  .light ⟨⟨100000000,99744978,15980234008,5358864,68569240⟩,⟨255022,6014571,45974000,18996800,133026313,28338734⟩,6,3,⟨⟨4118071,3640374,26501,986380,1036823⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow6,shiftRow6_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99756845,15979597039,5268847,69389179⟩,⟨243155,6023471,45974000,14359400,133026313,28518235⟩,6,3,⟨⟨4118071,3706263,26096,986662,1036823⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift15,listShift15_entry⟩ ⟨listShift5,listShift5_entry⟩,
  .light ⟨⟨100000000,99768729,15978959674,5169180,70200033⟩,⟨231271,6032357,45831300,9852500,137021896,29141938⟩,3,3,⟨⟨5057008,4470395,14734,992623,1018578⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift34,listShift34_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩]
private theorem part3_140_27 : Routed ((contacts3_140.drop 27).take 3) [] :=
  routed_complete (es := extra3_140_27) check3_140_27 (by decide +kernel) (by rfl)

theorem list3_140 : Routed contacts3_140 left3_140 :=
  (routed_append part3_140_0 (routed_append part3_140_11 (routed_append part3_140_19 part3_140_27)))

end Halfspace.Two.Test
