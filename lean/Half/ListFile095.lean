import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert4_051_0 : List RowCert := [
  .direct 1733000000 337346609 188076289 [(2,5,1042),(3,5,2261),(4,5,4982)],
  .other,
  .direct 1733000000 349423472 189148696 [(5,0,1210),(2,5,1324),(3,5,2885),(4,5,6385)],
  .other,
  .direct 1733000000 361507721 190168585 [(5,0,1666),(2,5,1764),(4,5,8608)],
  .other,
  .other,
  .other,
  .other,
  .other,
  .direct 1733000000 (-90395773) 147218782 [(4,4,3093),(4,5,1799)],
  .direct 1733000000 (-164382544) 182305312 [(2,2,1987),(2,4,1207)],
  .direct 1733000000 8294311 146398140 [(2,0,1387),(2,4,3703),(2,5,2066),(4,4,2949),(4,5,1078)],
  .direct 1733000000 (-111321390) 185643143 [(2,2,1342)]]
private theorem check4_051_0 : batchCheck ((contacts4_051.drop 0).take 14) cert4_051_0 = true := by decide +kernel
private def extra4_051_0 : List ExtraCert := [
  .light ⟨⟨100000000,99192208,11797507286,18200915,56725676⟩,⟨807792,17199823,46635200,78322000,129204295,13395255⟩,6,6,⟨⟨3029010,2050639,79640,887286,1065643⟩,4,[0, 6, 12]⟩⟩ ⟨listShift19,listShift19_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99212697,11796660581,18291478,58025818⟩,⟨787303,17190587,46635200,78322000,129204295,21038759⟩,6,6,⟨⟨3029010,2271757,78971,922356,1065643⟩,4,[0, 6, 12]⟩⟩ ⟨listShift19,listShift19_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift25,listShift25_entry⟩,
  .light ⟨⟨100000000,99233232,11795812993,18376845,59322025⟩,⟨766768,17180823,46635200,64103000,129204295,21056052⟩,6,4,⟨⟨3029010,2271757,78303,922690,1065643⟩,4,[0, 3, 6, 12]⟩⟩ ⟨listShift19,listShift19_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨listShift25,listShift25_entry⟩,
  .light ⟨⟨100000000,99253814,11794964521,18457063,60614345⟩,⟨746186,17170515,46635200,64103000,129204295,23359987⟩,6,4,⟨⟨3029010,2574658,77635,945242,1065643⟩,4,[0, 3, 6, 12]⟩⟩ ⟨listShift19,listShift19_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨listShift24,listShift24_entry⟩,
  .light ⟨⟨100000000,99274442,11794115161,18532172,61902826⟩,⟨725558,17159647,46141800,57296700,132287565,27876027⟩,4,4,⟨⟨3524641,3115782,45730,974421,1033343⟩,4,[0, 3, 12]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift10,listShift10_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .half 54,
  .half 55]
private theorem part4_051_0 : Routed ((contacts4_051.drop 0).take 14) [] :=
  routed_complete (es := extra4_051_0) check4_051_0 (by decide +kernel) (by rfl)

private def cert4_051_14 : List RowCert := [
  .direct 1733000000 43657895 149962958 [(2,2,4062),(2,4,2704),(2,5,1170),(4,4,2532)],
  .direct 1733000000 (-63753490) 189848650 [],
  .direct 1733000000 97011907 149667579 [(2,2,3107),(2,4,2468)],
  .direct 1733000000 145363555 149654435 [(2,2,2733)],
  .direct 1733000000 (-136266192) 138102296 [],
  .direct 1733000000 (-89242005) 144205731 [],
  .direct 1733000000 (-39774694) 147654584 [],
  .direct 1733000000 (-149422531) 184366363 [],
  .direct 1733000000 9199720 150354534 [],
  .direct 1733000000 (-100704421) 188770532 [],
  .direct 1733000000 58481358 151863009 [],
  .direct 1733000000 (-51842374) 192291051 [],
  .direct 1733000000 107858503 152322425 [],
  .direct 1733000000 157390932 151682163 [],
  .direct 1733000000 (-126090099) 142762366 [],
  .direct 1733000000 (-77223920) 147322908 [],
  .direct 1733000000 (-28224457) 150769964 [],
  .direct 1733000000 (-137854903) 187317104 [],
  .direct 1733000000 20913268 153113234 [],
  .direct 1733000000 (-89098894) 191479780 [],
  .direct 1733000000 70189012 154391328 [],
  .direct 1733000000 (-40211003) 194784659 [],
  .direct 1733000000 119606215 154606671 [],
  .direct 1733000000 169167058 153741851 []]
private theorem check4_051_14 : batchCheck ((contacts4_051.drop 14).take 24) cert4_051_14 = true := by decide +kernel
private def extra4_051_14 : List ExtraCert := [
  ]
private theorem part4_051_14 : Routed ((contacts4_051.drop 14).take 24) [] :=
  routed_complete (es := extra4_051_14) check4_051_14 (by decide +kernel) (by rfl)

private def cert4_051_38 : List RowCert := [
  .direct 1733000000 (-163241499) 140842130 [],
  .direct 1733000000 (-114488446) 146296582 [],
  .direct 1733000000 (-65591702) 150563088 [],
  .direct 1733000000 (-174927839) 185369082 [],
  .direct 1733000000 (-16561939) 153712069 [],
  .direct 1733000000 (-126273355) 190181063 [],
  .direct 1733000000 32604801 155792305 [],
  .direct 1733000000 (-77489374) 194116075 [],
  .direct 1733000000 81910776 156825054 [],
  .direct 1733000000 (-28572871) 197209730 [],
  .direct 1733000000 131358504 156809393 [],
  .direct 1733000000 180950448 155722774 [],
  .direct 1733000000 (-151669701) 144621076 [],
  .direct 1733000000 (-102876631) 149727495 [],
  .direct 1733000000 (-53952591) 153682129 [],
  .direct 1733000000 (-163367991) 188394568 [],
  .direct 1733000000 (-4893489) 156552823 [],
  .direct 1733000000 (-114685854) 192966341 [],
  .direct 1733000000 44302890 158378191 [],
  .direct 1733000000 (-65873727) 196680878 [],
  .direct 1733000000 93639031 159173369 [],
  .direct 1733000000 (-16928523) 199569031 [],
  .direct 1733000000 143117438 158932295 [],
  .direct 1733000000 192740577 157628151 []]
private theorem check4_051_38 : batchCheck ((contacts4_051.drop 38).take 24) cert4_051_38 = true := by decide +kernel
private def extra4_051_38 : List ExtraCert := [
  ]
private theorem part4_051_38 : Routed ((contacts4_051.drop 38).take 24) [] :=
  routed_complete (es := extra4_051_38) check4_051_38 (by decide +kernel) (by rfl)

private def cert4_051_62 : List RowCert := [
  .direct 1733000000 (-140079747) 148262105 [],
  .direct 1733000000 (-91260072) 153033748 []]
private theorem check4_051_62 : batchCheck ((contacts4_051.drop 62).take 2) cert4_051_62 = true := by decide +kernel
private def extra4_051_62 : List ExtraCert := [
  ]
private theorem part4_051_62 : Routed ((contacts4_051.drop 62).take 2) [] :=
  routed_complete (es := extra4_051_62) check4_051_62 (by decide +kernel) (by rfl)

theorem list4_051 : Routed contacts4_051 left4_051 :=
  (routed_append part4_051_0 (routed_append part4_051_14 (routed_append part4_051_38 part4_051_62)))

private def cert4_052_0 : List RowCert := [
  .direct 1733000000 (-42307061) 156692729 [],
  .direct 1733000000 (-151802218) 191336210 [],
  .direct 1733000000 6781286 159296264 [],
  .direct 1733000000 (-103092312) 195676156 [],
  .direct 1733000000 56007428 160875479 [],
  .direct 1733000000 (-54251948) 199176825 [],
  .direct 1733000000 105373836 161439748 [],
  .direct 1733000000 (-5277935) 201864728 [],
  .direct 1733000000 154883027 160978356 [],
  .direct 1733000000 204537469 159460485 [],
  .direct 1733000000 (-128485567) 151769217 [],
  .direct 1733000000 (-79637153) 156224062 [],
  .direct 1733000000 (-30655286) 159600680 [],
  .direct 1733000000 (-140230479) 194197705 [],
  .direct 1733000000 18462429 161947195 [],
  .direct 1733000000 (-91492715) 198313470 [],
  .direct 1733000000 67718433 163288048 [],
  .direct 1733000000 (-42624018) 201606343 [],
  .direct 1733000000 117115211 163627413 [],
  .direct 1733000000 6378913 204098830 [],
  .direct 1733000000 166655294 162950278 [],
  .direct 1733000000 216341147 161222066 [],
  .direct 1733000000 (-165631419) 149884788 [],
  .direct 1733000000 (-116884886) 155151284 []]
private theorem check4_052_0 : batchCheck ((contacts4_052.drop 0).take 24) cert4_052_0 = true := by decide +kernel
private def extra4_052_0 : List ExtraCert := [
  ]
private theorem part4_052_0 : Routed ((contacts4_052.drop 0).take 24) [] :=
  routed_complete (es := extra4_052_0) check4_052_0 (by decide +kernel) (by rfl)

private def cert4_052_24 : List RowCert := [
  .direct 1733000000 (-68008075) 159305217 [],
  .direct 1733000000 (-177289394) 192242369 [],
  .direct 1733000000 (-18997219) 162411332 [],
  .direct 1733000000 (-128652758) 196982420 [],
  .direct 1733000000 30149958 164509915 [],
  .direct 1733000000 (-79887043) 200881012 [],
  .direct 1733000000 79435926 165619422 [],
  .direct 1733000000 (-188851547) 226369541 [],
  .direct 1733000000 (-30989918) 203971675 [],
  .direct 1733000000 128863179 165739295 [],
  .direct 1733000000 18042042 206273200 [],
  .direct 1733000000 178434261 164850532 [],
  .direct 1733000000 228151632 162914990 [],
  .direct 1733000000 (-154052238) 153473729 [],
  .direct 1733000000 (-105278201) 158416304 [],
  .direct 1733000000 (-56372780) 162283257 [],
  .direct 1733000000 (-165733225) 195181777 [],
  .direct 1733000000 (-7332847) 165129483 [],
  .direct 1733000000 (-117069039) 199693444 [],
  .direct 1733000000 41843893 166988311 [],
  .direct 1733000000 (-68275278) 203381297 [],
  .direct 1733000000 91159927 167872807 [],
  .direct 1733000000 (-177318524) 228980052 [],
  .direct 1733000000 (-19349627) 206274900 []]
private theorem check4_052_24 : batchCheck ((contacts4_052.drop 24).take 24) cert4_052_24 = true := by decide +kernel
private def extra4_052_24 : List ExtraCert := [
  ]
private theorem part4_052_24 : Routed ((contacts4_052.drop 24).take 24) [] :=
  routed_complete (es := extra4_052_24) check4_052_24 (by decide +kernel) (by rfl)

private def cert4_052_48 : List RowCert := [
  .direct 1733000000 140617761 167778073 [],
  .direct 1733000000 29711475 208389571 [(5,5,1030)],
  .direct 1733000000 190219949 166681377 [],
  .direct 1733000000 239968948 164541178 [],
  .direct 1733000000 (-142471835) 156941518 [],
  .direct 1733000000 (-93665294) 161571081 [],
  .direct 1733000000 (-44731260) 165163602 [],
  .direct 1733000000 (-154171118) 198042872 [],
  .direct 1733000000 4337853 167759464 [],
  .direct 1733000000 (-105479303) 202333616 [],
  .direct 1733000000 53544254 169385915 [],
  .direct 1733000000 (-56657401) 205816651 [],
  .direct 1733000000 102890458 170051128 [],
  .direct 1733000000 (-165779819) 231532392 [],
  .direct 1733000000 (-7703127) 208517945 [],
  .direct 1733000000 152378979 169746199 []]
private theorem check4_052_48 : batchCheck ((contacts4_052.drop 48).take 16) cert4_052_48 = true := by decide +kernel
private def extra4_052_48 : List ExtraCert := [
  ]
private theorem part4_052_48 : Routed ((contacts4_052.drop 48).take 16) [] :=
  routed_complete (es := extra4_052_48) check4_052_48 (by decide +kernel) (by rfl)

theorem list4_052 : Routed contacts4_052 left4_052 :=
  (routed_append part4_052_0 (routed_append part4_052_24 part4_052_48))

end Halfspace.Two.Test
