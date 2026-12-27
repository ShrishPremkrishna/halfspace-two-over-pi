import Half.TestRatioPlan

/-! # Covering the fourth ratios between one and 2.1 -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b l : ℝ}
set_option maxHeartbeats 2000000

private def band0 : RatioPlan :=
  ⟨0,0.1,0.0125,0.99373,0.000201,1/9,0,0.707107,
    ⟨1000000,998605,0,0,708825⟩,⟨7636,19360,458400,58297,1396423,279000⟩⟩

private theorem band0_ok : band0.good ratioInv0 := by
  norm_num [RatioPlan.good,band0,ratioInv0,baseOrd,micro]

private theorem band0_stable (h : LowData k b l) (hl : 0 ≤ l) (hr : l ≤ 0.1) :
    Stable k 0.70 :=
  h.of_ratio (a := band0) hl hr ratioInv0_entry band0_ok (by decide +kernel)

private def band1 : RatioPlan :=
  ⟨0.1,0.18,0.0225,0.988685,0.000646,1/9,0,0.397635,
    ⟨1000000,998505,0,0,708752⟩,⟨7960,31285,458400,57965,1390967,279000⟩⟩

private theorem band1_ok : band1.good ratioInv1 := by
  norm_num [RatioPlan.good,band1,ratioInv1,baseOrd,micro]

private theorem band1_stable (h : LowData k b l) (hl : 0.1 ≤ l) (hr : l ≤ 0.18) :
    Stable k 0.70 :=
  h.of_ratio (a := band1) hl hr ratioInv1_entry band1_ok (by decide +kernel)

private def band2 : RatioPlan :=
  ⟨0.18,0.2,0.023646,0.988106,0.000735,1/9,0,0.343295,
    ⟨1000000,998480,0,0,708427⟩,⟨8017,32722,458400,60021,1389804,279000⟩⟩

private theorem band2_ok : band2.good ratioInv2 := by
  norm_num [RatioPlan.good,band2,ratioInv2,baseOrd,micro]

private theorem band2_stable (h : LowData k b l) (hl : 0.18 ≤ l) (hr : l ≤ 0.2) :
    Stable k 0.70 :=
  h.of_ratio (a := band2) hl hr ratioInv2_entry band2_ok (by decide +kernel)

private def band3 : RatioPlan :=
  ⟨0.2,0.23,0.025262,0.987288,0.000873,1/9,0,0.33437,
    ⟨1000000,998442,0,0,708462⟩,⟨8102,34772,458400,59458,1388161,279000⟩⟩

private theorem band3_ok : band3.good ratioInv3 := by
  norm_num [RatioPlan.good,band3,ratioInv3,baseOrd,micro]

private theorem band3_stable (h : LowData k b l) (hl : 0.2 ≤ l) (hr : l ≤ 0.23) :
    Stable k 0.70 :=
  h.of_ratio (a := band3) hl hr ratioInv3_entry band3_ok (by decide +kernel)

private def band4 : RatioPlan :=
  ⟨0.23,0.27,0.027261,0.986275,0.001065,0.322889/4,1/(4800*0.322889^3),0.322889,
    ⟨1000000,998392,0,0,707698⟩,⟨8214,37349,458400,64364,1386125,279000⟩⟩

private theorem band4_ok : band4.good ratioInv4 := by
  norm_num [RatioPlan.good,band4,ratioInv4,baseOrd,micro]

private theorem band4_stable (h : LowData k b l) (hl : 0.23 ≤ l) (hr : l ≤ 0.27) :
    Stable k 0.70 :=
  h.of_ratio (a := band4) hl hr ratioInv4_entry band4_ok (by decide +kernel)

private def band5 : RatioPlan :=
  ⟨0.27,0.35,0.030857,0.98445,0.001473,0.310202/4,1/(4800*0.310202^3),0.310202,
    ⟨1000000,998292,0,0,706618⟩,⟨8437,42094,458400,71052,1382456,279000⟩⟩

private theorem band5_ok : band5.good ratioInv5 := by
  norm_num [RatioPlan.good,band5,ratioInv5,baseOrd,micro]

private theorem band5_stable (h : LowData k b l) (hl : 0.27 ≤ l) (hr : l ≤ 0.35) :
    Stable k 0.70 :=
  h.of_ratio (a := band5) hl hr ratioInv5_entry band5_ok (by decide +kernel)

private def band6 : RatioPlan :=
  ⟨0.35,0.44,0.03444,0.982629,0.001965,0.290715/4,1/(4800*0.290715^3),0.290715,
    ⟨1000000,998180,0,0,703805⟩,⟨8688,46964,458400,89723,1378788,279000⟩⟩

private theorem band6_ok : band6.good ratioInv6 := by
  norm_num [RatioPlan.good,band6,ratioInv6,baseOrd,micro]

private theorem band6_stable (h : LowData k b l) (hl : 0.35 ≤ l) (hr : l ≤ 0.44) :
    Stable k 0.70 :=
  h.of_ratio (a := band6) hl hr ratioInv6_entry band6_ok (by decide +kernel)

private def band7 : RatioPlan :=
  ⟨0.44,0.6,0.04,0.979795,0.002913,0.27455/4,1/(4800*0.27455^3),0.27455,
    ⟨1000000,997980,0,0,700638⟩,⟨9141,54800,458400,110121,1373077,279000⟩⟩

private theorem band7_ok : band7.good ratioInv7 := by
  norm_num [RatioPlan.good,band7,ratioInv7,baseOrd,micro]

private theorem band7_stable (h : LowData k b l) (hl : 0.44 ≤ l) (hr : l ≤ 0.6) :
    Stable k 0.70 :=
  h.of_ratio (a := band7) hl hr ratioInv7_entry band7_ok (by decide +kernel)

private def band8 : RatioPlan :=
  ⟨0.6,0.8,0.045989,0.976734,0.004211,0.254066/4,1/(4800*0.254066^3),0.254066,
    ⟨1000000,997730,0,0,693876⟩,⟨9719,63622,458400,155163,1366897,279000⟩⟩

private theorem band8_ok : band8.good ratioInv8 := by
  norm_num [RatioPlan.good,band8,ratioInv8,baseOrd,micro]

private theorem band8_stable (h : LowData k b l) (hl : 0.6 ≤ l) (hr : l ≤ 0.8) :
    Stable k 0.70 :=
  h.of_ratio (a := band8) hl hr ratioInv8_entry band8_ok (by decide +kernel)

private def band9 : RatioPlan :=
  ⟨0.8,1.1,0.053706,0.972776,0.006358,0.236435/4,1/(4800*0.236435^3),0.236435,
    ⟨1000000,997355,0,0,685002⟩,⟨10619,75570,458400,213878,1358893,279000⟩⟩

private theorem band9_ok : band9.good ratioInv9 := by
  norm_num [RatioPlan.good,band9,ratioInv9,baseOrd,micro]

private theorem band9_stable (h : LowData k b l) (hl : 0.8 ≤ l) (hr : l ≤ 1.1) :
    Stable k 0.70 :=
  h.of_ratio (a := band9) hl hr ratioInv9_entry band9_ok (by decide +kernel)

theorem LowData.stable (h : LowData k b l) : Stable k 0.70 := by
  have hl0 := h.nonneg
  rcases le_total l 0.1 with hr|hl1
  · exact band0_stable h hl0 hr
  rcases le_total l 0.18 with hr|hl2
  · exact band1_stable h hl1 hr
  rcases le_total l 0.2 with hr|hl3
  · exact band2_stable h hl2 hr
  rcases le_total l 0.23 with hr|hl4
  · exact band3_stable h hl3 hr
  rcases le_total l 0.27 with hr|hl5
  · exact band4_stable h hl4 hr
  rcases le_total l 0.35 with hr|hl6
  · exact band5_stable h hl5 hr
  rcases le_total l 0.44 with hr|hl7
  · exact band6_stable h hl6 hr
  rcases le_total l 0.6 with hr|hl8
  · exact band7_stable h hl7 hr
  rcases le_total l 0.8 with hr|hl9
  · exact band8_stable h hl8 hr
  exact band9_stable h hl9 h.ratio

theorem uniform_low (he : EvenForm k) (hd : 400 ≤ mass k)
    (hb : 3 ≤ b) (hm : ∀ i, |vec k i| ≤ b) (ha : ∃ i, |vec k i| = b)
    (hr : ∑ i, vec k i ^ 4 ≤ 2.1*mass k) : Stable k 0.70 := by
  let l := (∑ i, vec k i ^ 4)/mass k - 1
  have hp : 0 < mass k := by linarith
  have hf : (∑ i, vec k i ^ 4) = (1+l)*mass k := by
    unfold l
    rw [add_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have hl : l ≤ 1.1 := by
    unfold l
    linarith only [(div_le_iff₀ hp).mpr hr]
  exact LowData.stable ⟨he,hd,hb,hm,ha,hf,hl⟩

end
end Halfspace.Two.Test
