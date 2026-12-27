import Half.SelGridCover

/-! # The 176 potential boxes, grouped by adjacent moment bands

Each number is a right endpoint in thousandths. The outer list gives
moment bands. Each band gives height columns with moment cuts inside
each column. The endpoints agree with SelectMiddleGrid.tsv. -/

namespace Halfspace.Two.Sel.Middle.Grid
noncomputable section

set_option maxHeartbeats 2000000

def bands : List Band := [
  (60,[(240,[60]),(280,[60])]),
  (80,[(220,[70,80]),(240,[70,80]),(280,[80]),(320,[80])]),
  (100,[(240,[100]),(280,[100]),(320,[100])]),
  (120,[(240,[120]),(280,[120]),(320,[120]),(360,[120])]),
  (140,[(240,[140]),(280,[140]),(320,[140]),(360,[140]),(400,[140])]),
  (160,[(240,[160]),(280,[160]),(320,[160]),(360,[160]),(400,[160])]),
  (190,[(260,[190]),(300,[190]),(330,[190]),(360,[190]),(390,[190]),(420,[190]),
    (450,[190])]),
  (220,[(260,[220]),(300,[220]),(330,[220]),(360,[220]),(390,[220]),(420,[220]),
    (450,[220]),(490,[220])]),
  (250,[(260,[250]),(300,[250]),(330,[250]),(345,[230,240,250]),(360,[230,240,250]),
    (375,[230,240,250]),(390,[230,240,250]),(420,[250]),(450,[250]),
    (490,[250]),(530,[250])]),
  (280,[(260,[260]),(300,[280]),(330,[280]),(345,[260,270,280]),(360,[260,270,280]),
    (375,[260,270,280]),(390,[260,270,280]),(405,[260,270,280]),(420,[260,270,280]),
    (450,[280]),(490,[280]),(530,[280])]),
  (290,[(300,[290]),(320,[290]),(340,[290]),(360,[290]),(370,[285,290]),
    (380,[285,290]),(390,[285,290]),(400,[285,290]),(420,[290]),(440,[290]),
    (460,[290]),(480,[290]),(500,[290]),(520,[290]),(540,[290])]),
  (300,[(310,[300]),(330,[300]),(350,[300]),(370,[300]),(390,[300]),(400,[295,300]),
    (410,[295,300]),(430,[300]),(450,[300]),(470,[300]),(490,[300]),
    (510,[300]),(530,[300]),(550,[300])]),
  (310,[(320,[310]),(340,[310]),(360,[310]),(370,[305,310]),(380,[305,310]),
    (390,[305,310]),(400,[305,310]),(420,[310]),(440,[310]),(460,[310]),
    (480,[310]),(500,[310]),(520,[310]),(540,[310]),(550,[310])]),
  (320,[(330,[320]),(350,[320]),(370,[320]),(390,[320]),(400,[315,320]),
    (410,[315,320]),(420,[315,320]),(430,[315,320]),(440,[315,320]),
    (450,[315,320]),(470,[320]),(490,[320]),(510,[320]),(530,[320]),
    (550,[320])]),
  (330,[(340,[330]),(360,[330]),(380,[330]),(400,[330]),(420,[330]),(430,[325,330]),
    (440,[325,330]),(450,[325,330]),(460,[325,330]),(480,[330]),(500,[330]),
    (520,[330]),(540,[330]),(550,[330])])]

theorem bands_valid : valid bands = true := by decide +kernel

def boxes := tiles bands

theorem box_count : boxes.length = 176 := by decide +kernel

/-- A conjunction in grid order. Each entry asks only for the witness
potentials and the corresponding packed Boolean theorem. -/
def Passed : List Tile → Prop
  | [] => True
  | r::rs => r.Passed ∧ Passed rs

def Checked : Prop := Passed boxes

lemma Passed.get {rs : List Tile} (hs : Passed rs) {r : Tile} (hr : r ∈ rs) : r.Passed := by
  induction rs with
  | nil => contradiction
  | cons s ss ih =>
    rw [Passed] at hs
    rcases List.mem_cons.mp hr with rfl|h
    · exact hs.1
    exact ih hs.2 h

theorem certified (checks : Checked) {n : ℕ} {a : Fin n → ℝ} {h b : ℝ}
    (ha : Path.Normalized a h b) (hl : 0.20 ≤ h) (hu : h ≤ 0.55) (hb : b ≤ 0.33) :
    Path.Certified upperContacts a b := by
  obtain ⟨r,hm,hi⟩ := cover bands_valid hl hu ha.bounds.1 ha.bounds.2 hb
  exact Tile.certified ha hi (Passed.get checks hm)

end
end Halfspace.Two.Sel.Middle.Grid
