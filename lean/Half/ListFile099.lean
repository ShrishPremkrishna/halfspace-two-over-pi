import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert4_059_0 : List RowCert := [
  .other,
  .direct 1733000000 362220316 182828696 [(5,0,1290),(2,5,1427),(3,5,3107),(4,5,6822)],
  .other,
  .direct 1733000000 373920500 183744445 [(5,0,1820),(2,5,1949),(4,5,9405)],
  .other,
  .other,
  .other,
  .drift 440675203691321,
  .drift 2773265090454839,
  .direct 1733000000 (-3638865) 140805063 [(4,0,1202),(4,4,4071),(4,5,2008)],
  .direct 1733000000 (-140142751) 175636047 [(2,2,2107),(2,4,1284),(4,4,1119)],
  .direct 1733000000 (-279734) 144320565 [(2,0,1303),(2,4,3609),(2,5,1992),(4,4,2797),(4,5,1169)],
  .direct 1733000000 (-97025021) 180892406 [(2,2,1378)],
  .direct 1733000000 60265480 143852046 [(2,2,4332),(2,4,2879),(2,5,1142),(4,4,2829)]]
private theorem check4_059_0 : batchCheck ((contacts4_059.drop 0).take 14) cert4_059_0 = true := by decide +kernel
private def extra4_059_0 : List ExtraCert := [
  .light ⟨⟨100000000,99240109,12196698179,17576750,57258565⟩,⟨759891,16482702,46635200,78322000,129204295,13774387⟩,6,6,⟨⟨3073887,2081021,75300,895067,1063555⟩,4,[0, 6, 12]⟩⟩ ⟨listShift19,listShift19_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift7,listShift7_entry⟩,
  .light ⟨⟨100000000,99259377,12195878106,17657429,58510776⟩,⟨740623,16475277,46635200,78322000,129204295,21372537⟩,6,6,⟨⟨3073887,2305415,74670,927994,1063555⟩,4,[0, 6, 12]⟩⟩ ⟨listShift19,listShift19_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift25,listShift25_entry⟩,
  .light ⟨⟨100000000,99278687,12195057228,17733215,59759245⟩,⟨721313,16467420,46635200,64103000,129204295,21388878⟩,6,4,⟨⟨3073887,2305415,74040,928309,1063555⟩,4,[0, 3, 6, 12]⟩⟩ ⟨listShift19,listShift19_entry⟩ ⟨listShift9,listShift9_entry⟩ ⟨listShift25,listShift25_entry⟩,
  .light ⟨⟨100000000,99298039,12194235540,17804149,61004019⟩,⟨701961,16459119,46635200,57296700,129204295,23608940⟩,6,4,⟨⟨3073887,2612803,73409,949157,1063555⟩,4,[0, 3, 6, 12]⟩⟩ ⟨listShift19,listShift19_entry⟩ ⟨listShift10,listShift10_entry⟩ ⟨listShift24,listShift24_entry⟩,
  .light ⟨⟨100000000,99317432,12193413042,17870262,62245129⟩,⟨682568,16450360,46141800,35805800,132287565,27984835⟩,4,4,⟨⟨3580150,3164852,43196,976128,1032267⟩,4,[0, 3, 12]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩]
private theorem part4_059_0 : Routed ((contacts4_059.drop 0).take 14) [] :=
  routed_complete (es := extra4_059_0) check4_059_0 (by decide +kernel) (by rfl)

private def cert4_059_14 : List RowCert := [
  .direct 1733000000 (-48578805) 183767887 [],
  .direct 1733000000 104311302 145074510 [(2,2,3172),(2,4,2516)],
  .direct 1733000000 153255459 144074174 [(2,2,2811)],
  .direct 1733000000 (-122358357) 136572239 [],
  .direct 1733000000 (-73472168) 140056723 [],
  .direct 1733000000 (-26512909) 143534776 [],
  .direct 1733000000 (-132052513) 179300160 [],
  .direct 1733000000 21122570 145677689 [],
  .direct 1733000000 (-84867975) 183199707 [],
  .direct 1733000000 68735529 146885345 [],
  .direct 1733000000 (-37574813) 186292566 [],
  .direct 1733000000 116516130 147056657 [],
  .direct 1733000000 164416173 146205948 [],
  .direct 1733000000 (-157010309) 134269991 [],
  .direct 1733000000 (-109842363) 139331326 [],
  .direct 1733000000 (-62546316) 143390243 [],
  .direct 1733000000 (-167905561) 177543465 [],
  .direct 1733000000 (-15123220) 146357174 [],
  .direct 1733000000 (-120821430) 182062756 [],
  .direct 1733000000 32421677 148310993 [],
  .direct 1733000000 (-73619953) 185750286 [],
  .direct 1733000000 80093466 149265442 [],
  .direct 1733000000 (-26298430) 188640234 [],
  .direct 1733000000 127893419 149221655 []]
private theorem check4_059_14 : batchCheck ((contacts4_059.drop 14).take 24) cert4_059_14 = true := by decide +kernel
private def extra4_059_14 : List ExtraCert := [
  ]
private theorem part4_059_14 : Routed ((contacts4_059.drop 14).take 24) [] :=
  routed_complete (es := extra4_059_14) check4_059_14 (by decide +kernel) (by rfl)

private def cert4_059_38 : List RowCert := [
  .direct 1733000000 175823979 148158026 [],
  .direct 1733000000 (-145804135) 137849048 [],
  .direct 1733000000 (-98593814) 142688542 [],
  .direct 1733000000 (-51268871) 146425311 [],
  .direct 1733000000 (-156700829) 180462870 [],
  .direct 1733000000 (-3820832) 149129881 [],
  .direct 1733000000 (-109591698) 184753159 [],
  .direct 1733000000 43751607 150838449 [],
  .direct 1733000000 (-62364490) 188230425 [],
  .direct 1733000000 91450677 151566002 [],
  .direct 1733000000 (-15016859) 190924581 [],
  .direct 1733000000 139278558 151307119 [],
  .direct 1733000000 187237450 150036517 [],
  .direct 1733000000 (-134569081) 141390915 [],
  .direct 1733000000 (-87338729) 145904307 [],
  .direct 1733000000 (-39986842) 149357937 [],
  .direct 1733000000 (-145490877) 183301231 [],
  .direct 1733000000 7487771 151806244 [],
  .direct 1733000000 (-98356381) 187370520 [],
  .direct 1733000000 55087305 153279252 [],
  .direct 1733000000 (-51103421) 190643927 [],
  .direct 1733000000 102813901 153786239 [],
  .direct 1733000000 (-3729582) 193147372 [],
  .direct 1733000000 150669761 153317380 []]
private theorem check4_059_38 : batchCheck ((contacts4_059.drop 38).take 24) cert4_059_38 = true := by decide +kernel
private def extra4_059_38 : List ExtraCert := [
  ]
private theorem part4_059_38 : Routed ((contacts4_059.drop 38).take 24) [] :=
  routed_complete (es := extra4_059_38) check4_059_38 (by decide +kernel) (by rfl)

private def cert4_059_62 : List RowCert := [
  .direct 1733000000 198657090 151843579 [],
  .direct 1733000000 (-123334339) 144797663 []]
private theorem check4_059_62 : batchCheck ((contacts4_059.drop 62).take 2) cert4_059_62 = true := by decide +kernel
private def extra4_059_62 : List ExtraCert := [
  ]
private theorem part4_059_62 : Routed ((contacts4_059.drop 62).take 2) [] :=
  routed_complete (es := extra4_059_62) check4_059_62 (by decide +kernel) (by rfl)

theorem list4_059 : Routed contacts4_059 left4_059 :=
  (routed_append part4_059_0 (routed_append part4_059_14 (routed_append part4_059_38 part4_059_62)))

private def cert4_060_0 : List RowCert := [
  .direct 1733000000 (-76077289) 149007058 [],
  .direct 1733000000 (-28699164) 152189852 [],
  .direct 1733000000 (-134275442) 186062118 [],
  .direct 1733000000 18802203 154392005 [],
  .direct 1733000000 (-87115516) 189917760 [],
  .direct 1733000000 66428910 155637105 [],
  .direct 1733000000 (-39836720) 192993166 [],
  .direct 1733000000 114183124 155929465 [],
  .direct 1733000000 7563418 195310589 [],
  .direct 1733000000 162067056 155255173 [],
  .direct 1733000000 210082917 153581553 [],
  .direct 1733000000 (-159256967) 143101242 [],
  .direct 1733000000 (-112093186) 148082206 [],
  .direct 1733000000 (-64810270) 152002918 [],
  .direct 1733000000 (-170122699) 184302634 [],
  .direct 1733000000 (-17405723) 154926539 [],
  .direct 1733000000 (-123054519) 188748811 [],
  .direct 1733000000 30122472 156891463 [],
  .direct 1733000000 (-75869084) 192397549 [],
  .direct 1733000000 77776442 157915565 [],
  .direct 1733000000 (-180900218) 217432111 [],
  .direct 1733000000 (-28564370) 195280342 [],
  .direct 1733000000 125558365 157998646 [],
  .direct 1733000000 18862158 197416066 []]
private theorem check4_060_0 : batchCheck ((contacts4_060.drop 0).take 24) cert4_060_0 = true := by decide +kernel
private def extra4_060_0 : List ExtraCert := [
  ]
private theorem part4_060_0 : Routed ((contacts4_060.drop 0).take 24) [] :=
  routed_complete (es := extra4_060_0) check4_060_0 (by decide +kernel) (by rfl)

private def cert4_060_24 : List RowCert := [
  .direct 1733000000 173470463 157123003 [],
  .direct 1733000000 221514952 155252579 [],
  .direct 1733000000 (-148035575) 146581683 [],
  .direct 1733000000 (-100846578) 151252287 [],
  .direct 1733000000 (-53537553) 154897956 [],
  .direct 1733000000 (-158921463) 187135692 [],
  .direct 1733000000 (-6106515) 157572804 [],
  .direct 1733000000 (-111828094) 191364322 [],
  .direct 1733000000 41448596 159308523 [],
  .direct 1733000000 (-64617069) 194812347 [],
  .direct 1733000000 89129918 160117861 [],
  .direct 1733000000 (-169718819) 219937242 [],
  .direct 1733000000 (-17286353) 197507494 [],
  .direct 1733000000 136939642 159996486 [],
  .direct 1733000000 30166656 199465508 [],
  .direct 1733000000 184880000 158923162 [],
  .direct 1733000000 232953212 156858612 [],
  .direct 1733000000 (-136809432) 149938886 [],
  .direct 1733000000 (-89594309) 154314765 [],
  .direct 1733000000 (-42259138) 157697578 [],
  .direct 1733000000 (-147714782) 189893194 [],
  .direct 1733000000 5198480 160132976 [],
  .direct 1733000000 (-100596150) 193911419 [],
  .direct 1733000000 52780593 161646726 []]
private theorem check4_060_24 : batchCheck ((contacts4_060.drop 24).take 24) cert4_060_24 = true := by decide +kernel
private def extra4_060_24 : List ExtraCert := [
  ]
private theorem part4_060_24 : Routed ((contacts4_060.drop 24).take 24) [] :=
  routed_complete (es := extra4_060_24) check4_060_24 (by decide +kernel) (by rfl)

private def cert4_060_48 : List RowCert := [
  .direct 1733000000 (-53359454) 197164428 [],
  .direct 1733000000 100489358 162246933 [],
  .direct 1733000000 (-158532139) 222386423 [],
  .direct 1733000000 (-6002654) 199676513 [],
  .direct 1733000000 148326974 161925460 [],
  .direct 1733000000 41476930 201460502 [],
  .direct 1733000000 196295687 160657753 [],
  .direct 1733000000 244397719 158401449 [],
  .direct 1733000000 (-125577390) 153180161 [],
  .direct 1733000000 (-78336415) 157275802 [],
  .direct 1733000000 (-30975003) 160406630 [],
  .direct 1733000000 (-136502642) 192578274 [],
  .direct 1733000000 16509278 162610970 [],
  .direct 1733000000 (-89358672) 196392652 [],
  .direct 1733000000 64118481 163909290 [],
  .direct 1733000000 (-42096224) 199455895 []]
private theorem check4_060_48 : batchCheck ((contacts4_060.drop 48).take 16) cert4_060_48 = true := by decide +kernel
private def extra4_060_48 : List ExtraCert := [
  ]
private theorem part4_060_48 : Routed ((contacts4_060.drop 48).take 16) [] :=
  routed_complete (es := extra4_060_48) check4_060_48 (by decide +kernel) (by rfl)

theorem list4_060 : Routed contacts4_060 left4_060 :=
  (routed_append part4_060_0 (routed_append part4_060_24 part4_060_48))

end Halfspace.Two.Test
