import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert3_115_0 : List RowCert := [
  .direct 1733000000 471352564 87569226 [(4,4,2279)],
  .other,
  .other,
  .direct 1733000000 401047181 104564073 [],
  .direct 1733000000 440952046 97105381 [(4,4,1329)],
  .direct 1733000000 480938649 87930273 [(3,4,1346),(4,4,3401)],
  .other,
  .other,
  .direct 1733000000 410601509 105228017 [],
  .direct 1733000000 450524100 97602980 [(4,4,1700)],
  .other,
  .other]
private theorem check3_115_0 : batchCheck ((contacts3_115.drop 0).take 12) cert3_115_0 = true := by decide +kernel
private def extra3_115_0 : List ExtraCert := [
  .light ⟨⟨100000000,99556261,14988840591,7593298,58506775⟩,⟨443739,6318685,46329000,65179700,130705776,23528251⟩,9,6,⟨⟨3391587,2340195,53997,940285,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99613345,14986021520,6113384,61054105⟩,⟨386655,6378888,46329000,65179700,130705776,25749596⟩,6,6,⟨⟨3996567,2757631,33151,973994,1039231⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99569490,14988166449,7607141,59483678⟩,⟨430510,6328742,46329000,65179700,130705776,23539304⟩,9,6,⟨⟨3391587,2340195,53572,940497,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99626671,14985345294,6094070,62000828⟩,⟨373329,6388914,46329000,35805800,130705776,25761754⟩,6,6,⟨⟨3996567,2757631,32694,974223,1039231⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99525908,14990305804,8781724,57602039⟩,⟨474092,6278744,46329000,65179700,130705776,15664692⟩,9,6,⟨⟨3391587,2296104,54847,935047,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99582740,14987491842,7614631,60454892⟩,⟨417260,6338782,46329000,65179700,130705776,23550408⟩,9,6,⟨⟨3391587,2340195,53147,940710,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift2,listShift2_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_115_0 : Routed ((contacts3_115.drop 0).take 12) [] :=
  routed_complete (es := extra3_115_0) check3_115_0 (by decide +kernel) (by rfl)

private def cert3_115_12 : List RowCert := [
  .other,
  .direct 1733000000 460100070 98049797 [(4,4,2295)],
  .other,
  .other,
  .other,
  .direct 1733000000 469679966 98446370 [(4,4,3403)],
  .other,
  .other,
  .other]
private theorem check3_115_12 : batchCheck ((contacts3_115.drop 12).take 9) cert3_115_12 = true := by decide +kernel
private def extra3_115_12 : List ExtraCert := [
  .light ⟨⟨100000000,99640019,14984668596,6066594,62940063⟩,⟨359981,6398922,46033000,35805800,133205668,25773911⟩,6,6,⟨⟨3996567,2757631,32236,974452,1039231⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99539084,14989632794,8807764,58589522⟩,⟨460916,6288795,46141800,65179700,132287565,15674353⟩,9,6,⟨⟨3391587,2296104,54422,935259,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99596012,14986816767,7615759,61420413⟩,⟨403988,6348806,46141800,65179700,132287565,23561460⟩,9,6,⟨⟨3391587,2340195,52722,940922,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99653389,14983991425,6030808,63871665⟩,⟨346611,6408913,46033000,35805800,133205668,25786016⟩,6,6,⟨⟨3996567,2757631,31779,974680,1039231⟩,3,[0, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99552280,14988959323,8828329,59572188⟩,⟨447720,6298829,46141800,65179700,132287565,15684060⟩,9,6,⟨⟨3391587,2296104,53997,935472,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99609304,14986141224,7610502,62380217⟩,⟨390696,6358812,46141800,57296700,132287565,23572564⟩,9,6,⟨⟨3391587,2340195,52296,941135,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift10,listShift10_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99666780,14983313778,5986530,64795454⟩,⟨333220,6418883,45974000,35805800,133026313,25798173⟩,6,6,⟨⟨3996567,2757631,31322,974909,1039231⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩]
private theorem part3_115_12 : Routed ((contacts3_115.drop 12).take 9) [] :=
  routed_complete (es := extra3_115_12) check3_115_12 (by decide +kernel) (by rfl)

private def cert3_115_21 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other,
  .other]
private theorem check3_115_21 : batchCheck ((contacts3_115.drop 21).take 8) cert3_115_21 = true := by decide +kernel
private def extra3_115_21 : List ExtraCert := [
  .light ⟨⟨100000000,99565497,14988285388,8843436,60550060⟩,⟨434503,6308848,46141800,65179700,132287565,15693721⟩,9,6,⟨⟨3391587,2296104,53572,935684,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99622618,14985465211,7598820,63334268⟩,⟨377382,6368801,46141800,42250700,132287565,23583669⟩,9,6,⟨⟨3391587,2340195,51871,941348,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99680193,14982635655,5933535,65711206⟩,⟨319807,6428834,45974000,35805800,133026313,25810278⟩,6,6,⟨⟨3996567,2757631,30865,975137,1039231⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99578735,14987610989,8853091,61523142⟩,⟨421265,6318851,46141800,65179700,132287565,24686125⟩,9,3,⟨⟨3391587,2882848,53147,967571,1058301⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨listShift24,listShift24_entry⟩,
  .light ⟨⟨100000000,99635953,14984788727,7580657,64282511⟩,⟨364047,6378772,46141800,42250700,132287565,23594721⟩,9,6,⟨⟨3391587,2340195,51446,941560,1058301⟩,3,[0, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift11,listShift11_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99693628,14981957053,5871548,66618650⟩,⟨306372,6438765,45974000,26471400,133026313,25822435⟩,6,6,⟨⟨3996567,2757631,30407,975366,1039231⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99649309,14984111771,7555939,65224873⟩,⟨350691,6388724,46141800,33379100,132287565,23605825⟩,9,3,⟨⟨3391587,2340195,51021,941773,1058301⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99707085,14981277972,5800247,67517465⟩,⟨292915,6448676,45974000,26471400,133026313,28183923⟩,6,6,⟨⟨3996567,3532965,29950,984459,1039231⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift13,listShift13_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩]
private theorem part3_115_21 : Routed ((contacts3_115.drop 21).take 8) [] :=
  routed_complete (es := extra3_115_21) check3_115_21 (by decide +kernel) (by rfl)

private def cert3_115_29 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .direct 1733000000 180758935 51134453 [(4,0,5181),(3,4,3275),(4,4,19462)],
  .direct 1800000000 244814817 58046171 [(2,0,4539),(4,0,1861),(2,3,2201),(2,4,12576),(3,4,1418),(4,4,11324)],
  .direct 1733000000 276681665 47971726 [(2,0,2759),(2,2,16616),(2,3,1790),(2,4,14857),(3,4,1151),(4,4,13902)],
  .direct 1800000000 317960174 36404169 [(2,2,8426),(2,4,7462)],
  .direct 1733000000 62313978 76886063 [],
  .direct 1733000000 90818938 70142288 [],
  .direct 1733000000 132310515 70349270 [],
  .direct 1733000000 170485434 67637371 [],
  .direct 1733000000 209624512 63862072 [],
  .direct 1733000000 248598887 58347396 [],
  .direct 1733000000 287710605 50571821 [],
  .direct 1733000000 326879982 39177116 []]
private theorem check3_115_29 : batchCheck ((contacts3_115.drop 29).take 16) cert3_115_29 = true := by decide +kernel
private def extra3_115_29 : List ExtraCert := [
  .light ⟨⟨100000000,99662687,14983434340,7524573,66161265⟩,⟨337313,6398657,46141800,33379100,132287565,23970652⟩,9,3,⟨⟨3391587,2475858,50596,953352,1058301⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨listShift4,listShift4_entry⟩,
  .light ⟨⟨100000000,99720563,14980598410,5719245,68407266⟩,⟨279437,6458564,45974000,18996800,133026313,28194504⟩,6,3,⟨⟨3996567,3532965,29493,984687,1039231⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow6,shiftRow6_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99734065,14979918366,5628084,69287596⟩,⟨265935,6468433,46033000,14359400,133205668,28376466⟩,6,3,⟨⟨3996567,3596910,29036,985031,1039231⟩,3,[0, 3, 6, 9]⟩⟩ ⟨shiftRow2,shiftRow2_entry⟩ ⟨listShift15,listShift15_entry⟩ ⟨listShift5,listShift5_entry⟩,
  .light ⟨⟨100000000,99747588,14979237837,5526222,70157919⟩,⟨252412,6478278,45831300,9977900,137021896,29070111⟩,3,3,⟨⟨4902323,4333653,16273,991845,1019804⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift44,listShift44_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩]
private theorem part3_115_29 : Routed ((contacts3_115.drop 29).take 16) [] :=
  routed_complete (es := extra3_115_29) check3_115_29 (by decide +kernel) (by rfl)

private def cert3_115_45 : List RowCert := [
  .direct 1733000000 (-119055468) 42825022 [],
  .direct 1733000000 (-46382236) 72619772 [],
  .direct 1733000000 (-15134704) 71073699 [],
  .direct 1733000000 25113219 73805242 [],
  .direct 1733000000 63428396 74458688 [],
  .direct 1733000000 102269156 74200874 [],
  .direct 1733000000 141073727 72797376 [],
  .direct 1733000000 179974344 70197288 [],
  .direct 1733000000 218940842 66236290 [],
  .direct 1733000000 257981714 60626873 [],
  .direct 1733000000 297096179 52821552 [],
  .direct 1733000000 336285772 41568312 [],
  .direct 1733000000 (-124406836) 61906663 [],
  .direct 1733000000 (-80818759) 68912109 [],
  .direct 1733000000 (-43250382) 72558603 [],
  .direct 1733000000 (-4509778) 75304358 [],
  .direct 1733000000 34088322 76895273 [],
  .direct 1733000000 72796174 77436468 [],
  .direct 1733000000 111564912 76929030 []]
private theorem check3_115_45 : batchCheck ((contacts3_115.drop 45).take 19) cert3_115_45 = true := by decide +kernel
private def extra3_115_45 : List ExtraCert := [
  ]
private theorem part3_115_45 : Routed ((contacts3_115.drop 45).take 19) [] :=
  routed_complete (es := extra3_115_45) check3_115_45 (by decide +kernel) (by rfl)

theorem list3_115 : Routed contacts3_115 left3_115 :=
  (routed_append part3_115_0 (routed_append part3_115_12 (routed_append part3_115_21 (routed_append part3_115_29 part3_115_45))))

private def cert3_116_0 : List RowCert := [
  .direct 1733000000 150405591 75336476 [],
  .direct 1733000000 189317027 72570697 [],
  .direct 1733000000 228300652 68471147 [],
  .direct 1733000000 267357378 62756236 [],
  .direct 1733000000 306488277 54899278 [],
  .direct 1733000000 345694437 43729129 [],
  .direct 1733000000 (-110554952) 67967237 [],
  .direct 1733000000 (-72399399) 72776578 [],
  .direct 1733000000 (-33841853) 76267847 [],
  .direct 1733000000 4730685 78627099 [],
  .direct 1733000000 43379456 79936048 [],
  .direct 1733000000 82095341 80233379 [],
  .direct 1733000000 120880953 79515621 [],
  .direct 1733000000 159736897 77739428 [],
  .direct 1733000000 198664178 74812990 [],
  .direct 1733000000 237663767 70575362 [],
  .direct 1733000000 276736684 64749328 [],
  .direct 1733000000 315883989 56824552 [],
  .direct 1733000000 355106782 45691415 [],
  .direct 1733000000 (-139765782) 66504609 [],
  .direct 1733000000 (-101602127) 72326485 [],
  .direct 1733000000 (-63114127) 76613718 [],
  .direct 1733000000 (-24589891) 79725870 [],
  .direct 1733000000 14005275 81771075 []]
private theorem check3_116_0 : batchCheck ((contacts3_116.drop 0).take 24) cert3_116_0 = true := by decide +kernel
private def extra3_116_0 : List ExtraCert := [
  ]
private theorem part3_116_0 : Routed ((contacts3_116.drop 0).take 24) [] :=
  routed_complete (es := extra3_116_0) check3_116_0 (by decide +kernel) (by rfl)

private def cert3_116_24 : List RowCert := [
  .direct 1733000000 52667796 82816917 [],
  .direct 1733000000 91399157 82887404 [],
  .direct 1733000000 130200155 81970932 [],
  .direct 1733000000 169071726 80018613 [],
  .direct 1733000000 208014822 76935539 [],
  .direct 1733000000 247030433 72560081 [],
  .direct 1733000000 286119582 66618215 [],
  .direct 1733000000 325283338 58612166 [],
  .direct 1733000000 364522811 47479510 [],
  .direct 1733000000 (-130794768) 71250485 [],
  .direct 1733000000 (-92342593) 76351535 [],
  .direct 1733000000 (-53870349) 80224950 [],
  .direct 1733000000 (-15327572) 82992226 [],
  .direct 1733000000 23282003 84752311 [],
  .direct 1733000000 61959700 85554235 [],
  .direct 1733000000 100706330 85411770 [],
  .direct 1733000000 139522798 84306268 [],
  .direct 1733000000 178410028 82184199 [],
  .direct 1733000000 217368983 78947846 [],
  .direct 1733000000 256400656 74434698 [],
  .direct 1733000000 295506083 68372894 [],
  .direct 1733000000 334686336 60274152 [],
  .direct 1733000000 373942534 49112168 [],
  .direct 1733000000 (-121523733) 75472067 []]
private theorem check3_116_24 : batchCheck ((contacts3_116.drop 24).take 24) cert3_116_24 = true := by decide +kernel
private def extra3_116_24 : List ExtraCert := [
  ]
private theorem part3_116_24 : Routed ((contacts3_116.drop 24).take 24) [] :=
  routed_complete (es := extra3_116_24) check3_116_24 (by decide +kernel) (by rfl)

private def cert3_116_48 : List RowCert := [
  .direct 1733000000 (-83110952) 80142430 [],
  .direct 1733000000 (-44619571) 83632807 [],
  .direct 1733000000 (-6062457) 86089731 [],
  .direct 1733000000 32562131 87587081 [],
  .direct 1733000000 71254959 88161300 [],
  .direct 1733000000 110016909 87817519 [],
  .direct 1733000000 148848882 86531213 [],
  .direct 1733000000 187751813 84244807 [],
  .direct 1733000000 226726667 80857994 [],
  .direct 1733000000 265774447 76207174 [],
  .direct 1733000000 304896194 70021770 [],
  .direct 1733000000 344092990 61820428 [],
  .direct 1733000000 383365962 50604164 [],
  .direct 1733000000 (-112315754) 79489047 [],
  .direct 1733000000 (-73871022) 83712232 [],
  .direct 1733000000 (-35366008) 86863037 []]
private theorem check3_116_48 : batchCheck ((contacts3_116.drop 48).take 16) cert3_116_48 = true := by decide +kernel
private def extra3_116_48 : List ExtraCert := [
  ]
private theorem part3_116_48 : Routed ((contacts3_116.drop 48).take 16) [] :=
  routed_complete (es := extra3_116_48) check3_116_48 (by decide +kernel) (by rfl)

theorem list3_116 : Routed contacts3_116 left3_116 :=
  (routed_append part3_116_0 (routed_append part3_116_24 part3_116_48))

end Halfspace.Two.Test
