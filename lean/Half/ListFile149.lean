import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert4_159_0 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .drift 11348708201055647,
  .drift 80532932298334469,
  .drift 491266079700841173,
  .direct 1733000000 (-90087548) 138675318 [(4,4,2652),(4,5,1037)],
  .direct 1733000000 (-79391461) 143111756 [(2,4,2523),(2,5,1087),(4,4,1846)],
  .direct 1733000000 65261888 116008609 [(4,0,1285),(4,4,5311),(4,5,1942)],
  .direct 1733000000 (-155097089) 163450736 [(2,2,1163)],
  .direct 1733000000 (-33916527) 143958065 [(2,2,2791),(2,4,1762),(4,4,1599)],
  .direct 1733000000 78061735 115122434 [(2,0,1340),(2,4,4697),(2,5,1892),(4,4,3758),(4,5,1149)]]
private theorem check4_159_0 : batchCheck ((contacts4_159.drop 0).take 14) cert4_159_0 = true := by decide +kernel
private def extra4_159_0 : List ExtraCert := [
  .light ⟨⟨100000000,99511398,15391193715,13821062,61373673⟩,⟨488602,12355572,46141800,65179700,132287565,23862246⟩,6,6,⟨⟨3411715,2354083,50312,943389,1050665⟩,4,[0, 6, 12]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow4,shiftRow4_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99470698,15393263649,14379432,58974994⟩,⟨529302,12311367,46635200,78322000,129204295,23014156⟩,9,4,⟨⟨2992344,2543492,79852,942508,1075102⟩,4,[0, 3, 9, 12]⟩⟩ ⟨listShift19,listShift19_entry⟩ ⟨listShift8,listShift8_entry⟩ ⟨listShift24,listShift24_entry⟩,
  .light ⟨⟨100000000,99523820,15390539711,13849978,62336880⟩,⟨476180,12355262,46141800,35805800,132287565,23873116⟩,6,4,⟨⟨3411715,2354083,49897,943596,1050665⟩,4,[0, 3, 6, 12]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99536260,15389885287,13875736,63297530⟩,⟨463740,12354842,46141800,35805800,132287565,23884039⟩,6,4,⟨⟨3411715,2354083,49481,943804,1050665⟩,4,[0, 3, 6, 12]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow3,shiftRow3_entry⟩,
  .light ⟨⟨100000000,99548718,15389230443,13898341,64255626⟩,⟨451282,12354310,45974000,35805800,133026313,28578717⟩,4,4,⟨⟨3996567,3532965,29036,984916,1025646⟩,4,[0, 3, 12]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow5,shiftRow5_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩]
private theorem part4_159_0 : Routed ((contacts4_159.drop 0).take 14) [] :=
  routed_complete (es := extra4_159_0) check4_159_0 (by decide +kernel) (by rfl)

private def cert4_159_14 : List RowCert := [
  .direct 1733000000 (-117032946) 166117382 [],
  .direct 1733000000 1214560 146081231 [(2,2,1770),(2,4,1282)],
  .direct 1733000000 123236334 114334320 [(2,2,5379),(2,4,3681),(2,5,1068),(4,4,3699)],
  .direct 1733000000 39497856 146960645 [(2,2,1158)],
  .direct 1733000000 158844024 113770666 [(2,2,3886),(2,4,3188)],
  .direct 1733000000 197361644 111983776 [(2,2,3322)],
  .direct 1733000000 (-101074340) 109251664 [],
  .direct 1733000000 (-55852432) 111687969 [],
  .direct 1733000000 (-138826982) 138630251 [],
  .direct 1733000000 (-20456227) 114060480 [],
  .direct 1733000000 (-101638200) 141717577 [],
  .direct 1733000000 17681315 115484538 [],
  .direct 1733000000 (-64190621) 144194279 [],
  .direct 1733000000 55149339 116397493 [],
  .direct 1733000000 (-145539748) 165240906 [],
  .direct 1733000000 (-26738427) 146174766 [],
  .direct 1733000000 92880369 116627234 [],
  .direct 1733000000 (-108231103) 168027028 [],
  .direct 1733000000 10789741 147643927 [],
  .direct 1733000000 130619778 116236692 [],
  .direct 1733000000 48374853 148620358 [],
  .direct 1733000000 168438605 115186249 [],
  .direct 1733000000 206318205 113457222 [],
  .direct 1733000000 (-123454782) 108312866 []]
private theorem check4_159_14 : batchCheck ((contacts4_159.drop 14).take 24) cert4_159_14 = true := by decide +kernel
private def extra4_159_14 : List ExtraCert := [
  ]
private theorem part4_159_14 : Routed ((contacts4_159.drop 14).take 24) [] :=
  routed_complete (es := extra4_159_14) check4_159_14 (by decide +kernel) (by rfl)

private def cert4_159_38 : List RowCert := [
  .direct 1733000000 (-85919740) 111533907 [],
  .direct 1733000000 (-48504022) 114228924 [],
  .direct 1733000000 (-129973244) 140899608 [],
  .direct 1733000000 (-10978211) 116213960 [],
  .direct 1733000000 (-92614361) 143779882 [],
  .direct 1733000000 26595872 117567410 [],
  .direct 1733000000 (-55196961) 146131971 [],
  .direct 1733000000 64235578 118290622 [],
  .direct 1733000000 (-136571410) 167167429 [],
  .direct 1733000000 (-17719279) 147974645 [],
  .direct 1733000000 101937245 118390349 [],
  .direct 1733000000 (-99248794) 169831699 [],
  .direct 1733000000 19819058 149321101 [],
  .direct 1733000000 139702761 117858973 [],
  .direct 1733000000 57418802 150178641 [],
  .direct 1733000000 177532585 116679484 [],
  .direct 1733000000 215427579 114822818 [],
  .direct 1733000000 (-151696433) 107056240 [],
  .direct 1733000000 (-114358327) 110920596 [],
  .direct 1733000000 (-76949670) 114078543 [],
  .direct 1733000000 (-158305510) 139795938 [],
  .direct 1733000000 (-39481584) 116546112 [],
  .direct 1733000000 (-120993046) 143069935 [],
  .direct 1733000000 (-1952658) 118365508 []]
private theorem check4_159_38 : batchCheck ((contacts4_159.drop 38).take 24) cert4_159_38 = true := by decide +kernel
private def extra4_159_38 : List ExtraCert := [
  ]
private theorem part4_159_38 : Routed ((contacts4_159.drop 38).take 24) [] :=
  routed_complete (es := extra4_159_38) check4_159_38 (by decide +kernel) (by rfl)

private def cert4_159_62 : List RowCert := [
  .direct 1733000000 (-83621721) 145801954 [],
  .direct 1733000000 35637918 119557406 []]
private theorem check4_159_62 : batchCheck ((contacts4_159.drop 62).take 2) cert4_159_62 = true := by decide +kernel
private def extra4_159_62 : List ExtraCert := [
  ]
private theorem part4_159_62 : Routed ((contacts4_159.drop 62).take 2) [] :=
  routed_complete (es := extra4_159_62) check4_159_62 (by decide +kernel) (by rfl)

theorem list4_159 : Routed contacts4_159 left4_159 :=
  (routed_append part4_159_0 (routed_append part4_159_14 (routed_append part4_159_38 part4_159_62)))

private def cert4_160_0 : List RowCert := [
  .direct 1733000000 (-164876814) 166059243 [],
  .direct 1733000000 (-46190841) 148016371 [],
  .direct 1733000000 73290772 120132994 [],
  .direct 1733000000 (-127599422) 169051376 [],
  .direct 1733000000 (-8699772) 149730434 [],
  .direct 1733000000 111006655 120093085 [],
  .direct 1733000000 (-90263781) 171597432 [],
  .direct 1733000000 28852149 150955357 [],
  .direct 1733000000 148786303 119428823 [],
  .direct 1733000000 66465607 151697030 [],
  .direct 1733000000 186630483 118121093 [],
  .direct 1733000000 224539980 116139191 [],
  .direct 1733000000 (-142729843) 109905069 [],
  .direct 1733000000 (-105366953) 113562150 [],
  .direct 1733000000 (-67945989) 116509730 [],
  .direct 1733000000 (-149335984) 142066831 [],
  .direct 1733000000 (-30464436) 118794661 [],
  .direct 1733000000 (-112010507) 145184347 [],
  .direct 1733000000 7078139 120447040 [],
  .direct 1733000000 (-74625981) 147772647 [],
  .direct 1733000000 44682456 121485198 [],
  .direct 1733000000 (-155914862) 168025387 [],
  .direct 1733000000 (-37181777) 149853551 [],
  .direct 1733000000 82349220 121917120 []]
private theorem check4_160_0 : batchCheck ((contacts4_160.drop 0).take 24) cert4_160_0 = true := by decide +kernel
private def extra4_160_0 : List ExtraCert := [
  ]
private theorem part4_160_0 : Routed ((contacts4_160.drop 0).take 24) [] :=
  routed_complete (es := extra4_160_0) check4_160_0 (by decide +kernel) (by rfl)

private def cert4_160_24 : List RowCert := [
  .direct 1733000000 (-118624539) 170894548 [],
  .direct 1733000000 322754 151442287 [],
  .direct 1733000000 120079160 121741339 [],
  .direct 1733000000 (-81275842) 173325235 [],
  .direct 1733000000 37888278 152548437 [],
  .direct 1733000000 157873024 120947008 [],
  .direct 1733000000 75515482 153176520 [],
  .direct 1733000000 195731581 119513267 [],
  .direct 1733000000 233655619 117407771 [],
  .direct 1733000000 (-133748286) 112673803 [],
  .direct 1733000000 (-96373806) 116109421 [],
  .direct 1733000000 (-58939272) 118862270 [],
  .direct 1733000000 (-140363597) 144278253 [],
  .direct 1733000000 (-21444247) 120971714 [],
  .direct 1733000000 (-103025029) 147244901 [],
  .direct 1733000000 16111972 122463705 [],
  .direct 1733000000 (-65627284) 149694027 [],
  .direct 1733000000 53730076 123353198 [],
  .direct 1733000000 (-146950032) 169948834 [],
  .direct 1733000000 (-28169726) 151645142 [],
  .direct 1733000000 91410777 123645564 [],
  .direct 1733000000 (-109646751) 172698204 [],
  .direct 1733000000 9348296 153111631 [],
  .direct 1733000000 129154808 123337185 []]
private theorem check4_160_24 : batchCheck ((contacts4_160.drop 24).take 24) cert4_160_24 = true := by decide +kernel
private def extra4_160_24 : List ExtraCert := [
  ]
private theorem part4_160_24 : Routed ((contacts4_160.drop 24).take 24) [] :=
  routed_complete (es := extra4_160_24) check4_160_24 (by decide +kernel) (by rfl)

private def cert4_160_48 : List RowCert := [
  .direct 1733000000 (-72284973) 175016185 [],
  .direct 1733000000 46927452 154101560 [],
  .direct 1733000000 166962920 122415379 [],
  .direct 1733000000 84568433 154618167 [],
  .direct 1733000000 204835887 120857629 [],
  .direct 1733000000 242774502 118630003 [],
  .direct 1733000000 (-124765421) 115345166 [],
  .direct 1733000000 (-87377487) 118572598 [],
  .direct 1733000000 (-49929588) 121139866 [],
  .direct 1733000000 (-131388298) 146432857 [],
  .direct 1733000000 (-12421032) 123081159 [],
  .direct 1733000000 (-94036615) 149253772 [],
  .direct 1733000000 25148858 124418551 [],
  .direct 1733000000 (-56625622) 151567913 [],
  .direct 1733000000 62780780 125164018 [],
  .direct 1733000000 (-137982319) 171830973 []]
private theorem check4_160_48 : batchCheck ((contacts4_160.drop 48).take 16) cert4_160_48 = true := by decide +kernel
private def extra4_160_48 : List ExtraCert := [
  ]
private theorem part4_160_48 : Routed ((contacts4_160.drop 48).take 16) [] :=
  routed_complete (es := extra4_160_48) check4_160_48 (by decide +kernel) (by rfl)

theorem list4_160 : Routed contacts4_160 left4_160 :=
  (routed_append part4_160_0 (routed_append part4_160_24 part4_160_48))

end Halfspace.Two.Test
