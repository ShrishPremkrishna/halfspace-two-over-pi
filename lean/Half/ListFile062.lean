import Half.ListParts
import Half.ListFurther

/-! Generated from SelContacts by ListLean.md. -/
namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private def cert3_125_0 : List RowCert := [
  .other,
  .other,
  .other,
  .other,
  .other,
  .direct 1900000000 221927040 69185769 [(4,0,4855),(3,4,2657),(4,4,15515)],
  .direct 1733000000 236915416 52878694 [(2,0,6436),(4,0,2627),(2,3,3164),(2,4,19830),(3,4,2173),(4,4,18183)],
  .direct 1800000000 281786464 47116026 [(2,0,1626),(2,2,10232),(2,4,7527),(4,4,7883)],
  .direct 1800000000 317901505 35640748 [(2,2,8267),(2,4,7304)],
  .direct 1733000000 55023461 65434697 [],
  .direct 1733000000 101585801 71043153 [],
  .direct 1733000000 137067559 68464237 [],
  .direct 1733000000 175540674 66204261 [],
  .direct 1733000000 213301700 62327060 []]
private theorem check3_125_0 : batchCheck ((contacts3_125.drop 0).take 14) cert3_125_0 = true := by decide +kernel
private def extra3_125_0 : List ExtraCert := [
  .light ⟨⟨100000000,99718039,15381108425,5650482,67610650⟩,⟨281961,6263845,45974000,23768300,133026313,28244932⟩,6,6,⟨⟨4045607,3576316,28669,985188,1038231⟩,3,[0, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift14,listShift14_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99676018,15383204903,7331201,66296401⟩,⟨323982,6216646,46141800,33379100,132287565,25406644⟩,9,3,⟨⟨3431726,2539477,48405,958260,1056827⟩,3,[0, 3, 9]⟩⟩ ⟨listShift16,listShift16_entry⟩ ⟨listShift12,listShift12_entry⟩ ⟨listShift3,listShift3_entry⟩,
  .light ⟨⟨100000000,99730828,15380446733,5569442,68474884⟩,⟨269172,6273327,45974000,18996800,133026313,28255059⟩,6,3,⟨⟨4045607,3576316,28234,985406,1038231⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨shiftRow6,shiftRow6_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩,
  .light ⟨⟨100000000,99743637,15379784595,5478673,69330027⟩,⟨256363,6282791,45974000,14359400,133026313,28435942⟩,6,3,⟨⟨4045607,3641046,27798,985723,1038231⟩,3,[0, 3, 6, 9]⟩⟩ ⟨listShift1,listShift1_entry⟩ ⟨listShift15,listShift15_entry⟩ ⟨listShift5,listShift5_entry⟩,
  .light ⟨⟨100000000,99756467,15379122011,5377646,70175548⟩,⟨243533,6292237,45831300,9852500,137021896,29100147⟩,3,3,⟨⟨4964775,4388861,15625,992173,1019295⟩,3,[0, 3, 9]⟩⟩ ⟨listShift0,listShift0_entry⟩ ⟨listShift34,listShift34_entry⟩ ⟨shiftRow0,shiftRow0_entry⟩]
private theorem part3_125_0 : Routed ((contacts3_125.drop 0).take 14) [] :=
  routed_complete (es := extra3_125_0) check3_125_0 (by decide +kernel) (by rfl)

private def cert3_125_14 : List RowCert := [
  .direct 1733000000 251338012 56876696 [],
  .direct 1733000000 289385989 49246591 [],
  .direct 1733000000 327517995 38119186 [],
  .direct 1733000000 (-58860329) 80113384 [],
  .direct 1733000000 (-46318412) 65521122 [],
  .direct 1733000000 (-3182377) 71627034 [],
  .direct 1733000000 33174468 72558402 [],
  .direct 1733000000 71145313 73238955 [],
  .direct 1733000000 108820510 72756426 [],
  .direct 1733000000 146645011 71241027 [],
  .direct 1733000000 184514654 68579786 [],
  .direct 1733000000 222455472 64618240 [],
  .direct 1733000000 260462214 59076214 [],
  .direct 1733000000 298537293 51422325 [],
  .direct 1733000000 336681274 40445909 [],
  .direct 1733000000 (-161273786) 52593628 [(2,2,1154)],
  .direct 1733000000 (-104854358) 65114865 [],
  .direct 1733000000 (-70771813) 68445492 [],
  .direct 1733000000 (-32636762) 72095687 [],
  .direct 1733000000 4809513 74399938 [],
  .direct 1733000000 42464592 75711632 [],
  .direct 1733000000 80153383 76031865 [],
  .direct 1733000000 117912248 75364853 [],
  .direct 1733000000 155734579 73669310 []]
private theorem check3_125_14 : batchCheck ((contacts3_125.drop 14).take 24) cert3_125_14 = true := by decide +kernel
private def extra3_125_14 : List ExtraCert := [
  ]
private theorem part3_125_14 : Routed ((contacts3_125.drop 14).take 24) [] :=
  routed_complete (es := extra3_125_14) check3_125_14 (by decide +kernel) (by rfl)

private def cert3_125_38 : List RowCert := [
  .direct 1733000000 193622776 70856266 [],
  .direct 1733000000 231577344 66768165 [],
  .direct 1733000000 269599241 61131102 [],
  .direct 1733000000 307689360 53435186 [],
  .direct 1733000000 345848651 42549533 [],
  .direct 1733000000 (-135104660) 62592895 [],
  .direct 1733000000 (-98838394) 68229275 [],
  .direct 1733000000 (-61209700) 72461652 [],
  .direct 1733000000 (-23716770) 75528598 [],
  .direct 1733000000 13869781 77550275 [],
  .direct 1733000000 51513540 78597178 [],
  .direct 1733000000 89221608 78695095 [],
  .direct 1733000000 126993630 77834775 [],
  .direct 1733000000 164830614 75969880 [],
  .direct 1733000000 202733348 73008743 [],
  .direct 1733000000 240702695 68793808 [],
  .direct 1733000000 278739539 63055986 [],
  .direct 1733000000 316844798 55301944 [],
  .direct 1733000000 355019426 44461966 [],
  .direct 1733000000 (-127200943) 67250521 [],
  .direct 1733000000 (-89678435) 72258605 [],
  .direct 1733000000 (-52219665) 76068114 [],
  .direct 1733000000 (-14684059) 78789942 [],
  .direct 1733000000 22911448 80528870 []]
private theorem check3_125_38 : batchCheck ((contacts3_125.drop 38).take 24) cert3_125_38 = true := by decide +kernel
private def extra3_125_38 : List ExtraCert := [
  ]
private theorem part3_125_38 : Routed ((contacts3_125.drop 38).take 24) [] :=
  routed_complete (es := extra3_125_38) check3_125_38 (by decide +kernel) (by rfl)

private def cert3_125_62 : List RowCert := [
  .direct 1733000000 60570020 81335302 [],
  .direct 1733000000 98292056 81224970 []]
private theorem check3_125_62 : batchCheck ((contacts3_125.drop 62).take 2) cert3_125_62 = true := by decide +kernel
private def extra3_125_62 : List ExtraCert := [
  ]
private theorem part3_125_62 : Routed ((contacts3_125.drop 62).take 2) [] :=
  routed_complete (es := extra3_125_62) check3_125_62 (by decide +kernel) (by rfl)

theorem list3_125 : Routed contacts3_125 left3_125 :=
  (routed_append part3_125_0 (routed_append part3_125_14 (routed_append part3_125_38 part3_125_62)))

private def cert3_126_0 : List RowCert := [
  .direct 1733000000 136078391 80181358 [],
  .direct 1733000000 173929821 78153653 [],
  .direct 1733000000 211847182 75047699 [],
  .direct 1733000000 249831332 70705739 [],
  .direct 1733000000 287883165 64862249 [],
  .direct 1733000000 326003604 57036751 [],
  .direct 1733000000 364193609 46206693 [],
  .direct 1733000000 (-118096002) 71459905 [],
  .direct 1733000000 (-80687599) 76040826 [],
  .direct 1733000000 (-43199938) 79464063 [],
  .direct 1733000000 (-5652679) 81877751 [],
  .direct 1733000000 31956961 83357053 [],
  .direct 1733000000 69629485 83940015 [],
  .direct 1733000000 107365683 83633463 [],
  .direct 1733000000 145166335 82415035 [],
  .direct 1733000000 183032253 80230028 [],
  .direct 1733000000 220964275 76982020 [],
  .direct 1733000000 258963267 72512801 [],
  .direct 1733000000 297030127 66559381 [],
  .direct 1733000000 335165785 58651120 [],
  .direct 1733000000 373371209 47801832 [],
  .direct 1733000000 (-146431820) 69986297 [],
  .direct 1733000000 (-109120991) 75454382 [],
  .direct 1733000000 (-71678424) 79592646 []]
private theorem check3_126_0 : batchCheck ((contacts3_126.drop 0).take 24) cert3_126_0 = true := by decide +kernel
private def extra3_126_0 : List ExtraCert := [
  ]
private theorem part3_126_0 : Routed ((contacts3_126.drop 0).take 24) [] :=
  routed_complete (es := extra3_126_0) check3_126_0 (by decide +kernel) (by rfl)

private def cert3_126_24 : List RowCert := [
  .direct 1733000000 (-34179155) 82678056 [],
  .direct 1733000000 3382041 84810326 [],
  .direct 1733000000 41005528 86049672 [],
  .direct 1733000000 78692084 86423239 [],
  .direct 1733000000 116442469 85930673 [],
  .direct 1733000000 154257475 84544636 [],
  .direct 1733000000 192137916 82207016 [],
  .direct 1733000000 230084636 78819275 [],
  .direct 1733000000 268098507 74222506 [],
  .direct 1733000000 306180433 68155367 [],
  .direct 1733000000 344331350 60154554 [],
  .direct 1733000000 382552234 49261671 [],
  .direct 1733000000 (-137558000) 74381798 [],
  .direct 1733000000 (-100119065) 79182582 [],
  .direct 1733000000 (-62668363) 82951268 [],
  .direct 1733000000 (-25155112) 85729567 [],
  .direct 1733000000 12419804 87603275 [],
  .direct 1733000000 50057200 88618959 [],
  .direct 1733000000 87757817 88795062 [],
  .direct 1733000000 125522425 88125190 [],
  .direct 1733000000 163351818 86577723 [],
  .direct 1733000000 201246818 84091504 [],
  .direct 1733000000 239208273 80565970 [],
  .direct 1733000000 277237060 75841293 []]
private theorem check3_126_24 : batchCheck ((contacts3_126.drop 24).take 24) cert3_126_24 = true := by decide +kernel
private def extra3_126_24 : List ExtraCert := [
  ]
private theorem part3_126_24 : Routed ((contacts3_126.drop 24).take 24) [] :=
  routed_complete (es := extra3_126_24) check3_126_24 (by decide +kernel) (by rfl)

private def cert3_126_48 : List RowCert := [
  .direct 1733000000 315334091 69656998 [],
  .direct 1733000000 353500308 61554991 [],
  .direct 1733000000 391736694 50597683 [],
  .direct 1733000000 (-91121211) 82708976 [],
  .direct 1733000000 (-53654840) 86137230 [],
  .direct 1733000000 (-16128060) 88635454 [],
  .direct 1733000000 21460648 90269437 [],
  .direct 1733000000 59111981 91075251 [],
  .direct 1733000000 96826691 91064082 [],
  .direct 1733000000 134605555 90224397 [],
  .direct 1733000000 172449371 88520830 [],
  .direct 1733000000 210358965 85889458 [],
  .direct 1733000000 248335192 82227746 [],
  .direct 1733000000 286378934 77374724 [],
  .direct 1733000000 324491109 71070092 [],
  .direct 1733000000 362672667 62859128 []]
private theorem check3_126_48 : batchCheck ((contacts3_126.drop 48).take 16) cert3_126_48 = true := by decide +kernel
private def extra3_126_48 : List ExtraCert := [
  ]
private theorem part3_126_48 : Routed ((contacts3_126.drop 48).take 16) [] :=
  routed_complete (es := extra3_126_48) check3_126_48 (by decide +kernel) (by rfl)

theorem list3_126 : Routed contacts3_126 left3_126 :=
  (routed_append part3_126_0 (routed_append part3_126_24 part3_126_48))

end Halfspace.Two.Test
