import Half.SelAData
import Half.SelACert

/-! # All radii and directional peaks are covered by the Region A sums -/

namespace Halfspace.Two.Sel.RegionA
open Real Q
noncomputable section

def Covered (i : ℕ) (r u P : ℝ) : Prop :=
  ∃ B : Box, accepted B (coeff i) = true ∧ B.high = decide (i ≠ 0) ∧
    B.r.val ≤ r ∧ r ≤ B.R.val ∧ B.p.val ≤ P ∧ P ≤ B.q.val ∧ B.U.val ≤ u

def base (r : ℝ) := 2.8284 - 0.4*r - r^2/12.7

lemma base_anti {r R : ℝ} (hr : 0 ≤ r) (hr' : r ≤ R) : base R ≤ base r := by
  unfold base
  gcongr

lemma low_tile {l h U d j n : ℕ} {r u P : ℝ}
    (hc : accepted (box false l h 0 500 U d j n) 3450 = true)
    (hp : 0 ≤ P) (hq : P ≤ 1/2) (hu : base r ≤ u) (hl : (milli l).val ≤ r)
    (hh : r ≤ (milli h).val) (ha : (milli U).val ≤ base (milli h).val) :
    Covered 0 r u P := by
  refine ⟨box false l h 0 500 U d j n,hc,rfl,hl,hh,?_,hq.trans_eq val_half.symm,?_⟩
  · change (milli 0).val ≤ P
    simpa [val_milli] using hp
  · exact ha.trans ((base_anti ((milli l).nonneg.trans hl) hh).trans hu)

lemma low_cover {r u P : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.692)
    (hp : 0 ≤ P) (hq : P ≤ 1/2) (hu : base r ≤ u) : Covered 0 r u P := by
  have h₀ : (milli 0).val ≤ r := by simpa [val_milli] using hr
  rcases le_total r (milli 40).val with hi|h₀
  · exact low_tile low_0_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 80).val with hi|h₀
  · exact low_tile low_40_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 120).val with hi|h₀
  · exact low_tile low_80_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 160).val with hi|h₀
  · exact low_tile low_120_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 200).val with hi|h₀
  · exact low_tile low_160_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 240).val with hi|h₀
  · exact low_tile low_200_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 280).val with hi|h₀
  · exact low_tile low_240_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 320).val with hi|h₀
  · exact low_tile low_280_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 360).val with hi|h₀
  · exact low_tile low_320_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 400).val with hi|h₀
  · exact low_tile low_360_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 440).val with hi|h₀
  · exact low_tile low_400_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 480).val with hi|h₀
  · exact low_tile low_440_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 520).val with hi|h₀
  · exact low_tile low_480_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 560).val with hi|h₀
  · exact low_tile low_520_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 600).val with hi|h₀
  · exact low_tile low_560_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 640).val with hi|h₀
  · exact low_tile low_600_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  rcases le_total r (milli 680).val with hi|h₀
  · exact low_tile low_640_0 hp hq hu h₀ hi (by norm_num [base,val_milli])
  have hi : r ≤ (milli 692).val := by norm_num [val_milli]; linarith
  exact low_tile low_680_0 hp hq hu h₀ hi (by norm_num [base,val_milli])

lemma high_cover {i : ℕ} {r u P : ℝ} (hi : 0 < i) (hi' : i < 6)
    (hr : (milli (topR (i-1))).val ≤ r) (hr' : r ≤ (milli (topR i)).val)
    (hp : 0 ≤ P) (hq : P ≤ 1/2) (hu : (milli (first i)).val ≤ u) :
    Covered i r u P := by
  have hp' : (milli 0).val ≤ P := by simpa [val_milli] using hp
  have hq' : P ≤ (milli 500).val := hq.trans_eq val_half.symm
  interval_cases i
  · rcases le_total P (milli 375).val with h|h
    · exact ⟨_, first_692_0,rfl,hr,hr',hp',h,hu⟩
    rcases le_total P (milli 440).val with g|g
    · exact ⟨_, first_692_375,rfl,hr,hr',h,g,hu⟩
    exact ⟨_, first_692_440,rfl,hr,hr',g,hq',hu⟩
  · rcases le_total r (milli 770).val with hl|hl
    · rcases le_total P (milli 360).val with h|h
      · exact ⟨_, second_710_0,rfl,hr,hl,hp',h,hu⟩
      rcases le_total P (milli 415).val with g|g
      · exact ⟨_, second_710_360,rfl,hr,hl,h,g,hu⟩
      rcases le_total P (milli 450).val with f|f
      · exact ⟨_, second_710_415,rfl,hr,hl,g,f,hu⟩
      exact ⟨_, second_710_450,rfl,hr,hl,f,hq',hu⟩
    exact ⟨_, second_770_0,rfl,hl,hr',hp',hq',hu⟩
  · exact ⟨_, third_815_0,rfl,hr,hr',hp',hq',hu⟩
  · exact ⟨_, fourth_900_0,rfl,hr,hr',hp',hq',hu⟩
  · exact ⟨_, fifth_1050_0,rfl,hr,hr',hp',hq',hu⟩

end
end Halfspace.Two.Sel.RegionA
