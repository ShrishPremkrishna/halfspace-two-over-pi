import Half.MatrixFar

/-! # Three twos, and six or eight ones with many twos -/
namespace Halfspace.Two.Form
open Sample Real Lean.Grind.CommRing Halfspace.Two.Poly Halfspace.Two.Count
noncomputable section

def threeTest : Bool :=
  let M := var 80 0
  let h := Expr.natCast 3
  signs M h (endN M h (.natCast 5) (.natCast 2)) (endD M h (.natCast 5) (.natCast 2))
    (driftE h) true

/-- The number of twos is 2n+k, with n at least 12. -/
def twos (k : ℕ) : Expr := .add (.mul (.natCast 2) (var 12 0)) (.natCast k)
def sixOdd : Bool :=
  let n := var 12 0
  signs (.natCast 3) (twos 1) (.add (.mul (.natCast 8) n) (.natCast 10))
    (.add (.add (.mul (.natCast 32) (.pow n 2)) (.mul (.natCast 76) n)) (.natCast 30))
    (driftE (twos 1)) false
def sixEven : Bool :=
  signs (.natCast 3) (twos 2) (.natCast 2) (.add (.mul (.natCast 8) (var 12 0)) (.natCast 13))
    (driftE (twos 2)) false
def eightOdd : Bool :=
  signs (.natCast 4) (twos 1) (ratN (.natCast 4) (twos 1) (.natCast 5) (.natCast 2))
    (ratD (.natCast 4) (twos 1) (.natCast 5) (.natCast 2)) (driftE (twos 1)) false
def eightEven : Bool :=
  let y := Expr.sub (.natCast 0) (.natCast 5)
  signs (.natCast 4) (twos 2) (ratN (.natCast 4) (twos 2) y (.natCast 2))
    (ratD (.natCast 4) (twos 2) y (.natCast 2)) (driftE (twos 2)) false

set_option maxRecDepth 100000 in
theorem strip_checks : threeTest = true ∧ sixOdd = true ∧ sixEven = true ∧
    eightOdd = true ∧ eightEven = true := by decide +kernel

lemma drift_eq' (h : ℝ) : drift c h = 49*(h+3) := by
  simp only [drift,c]; norm_num

lemma cast_two : ((2:ℕ):ℝ) = 2 := rfl

theorem three_win {m : ℕ} (hm : 160 ≤ m) (he : Even m) {r : ℝ} (hr : r ≤ 0.7) :
    MixedAt 3 m r := by
  have hc : (160:ℝ) ≤ m := by exact_mod_cast hm
  have hM : (80:ℝ) ≤ (m:ℝ)/2 := by linarith
  obtain ⟨e,p⟩ := end_frac (M := (m:ℝ)/2) (h := 3) (n := 5) (d := 2) (by linarith) le_rfl
    (by norm_num) (by norm_num)
  have ht := signs_eval (f := shift ((m:ℝ)/2-80) 0) strip_checks.1
    (shift_nn (by linarith) le_rfl)
  have eM : ((80:ℕ):ℝ)+((m:ℝ)/2-80) = (m:ℝ)/2 := by norm_num
  have ec : ∀ i < 12, 0 ≤ nums c ((m:ℝ)/2) 3 (eN c ((m:ℝ)/2) 3 5 2)
      (eD c ((m:ℝ)/2) 3 5 2) true (drift c 3) i := by
    intro i hi
    have hr := ht i hi
    change 0 ≤ nums c (((80:ℕ):ℝ)+((m:ℝ)/2-80)) ((3:ℕ):ℝ)
      (eN c (((80:ℕ):ℝ)+((m:ℝ)/2-80)) ((3:ℕ):ℝ) ((5:ℕ):ℝ) ((2:ℕ):ℝ))
      (eD c (((80:ℕ):ℝ)+((m:ℝ)/2-80)) ((3:ℕ):ℝ) ((5:ℕ):ℝ) ((2:ℕ):ℝ)) true
      (drift c ((3:ℕ):ℝ)) i at hr
    rw [eM] at hr
    exact hr
  have hf := fine_three (by linarith) rfl p ec
  rw [← e,← Box.three he (by omega),drift_eq'] at hf
  intro q
  exact fine_win (h := 3) (by norm_num) (by omega) he hr hf

lemma odd_or_even {h : ℕ} (hh : 25 ≤ h) : ∃ n, 12 ≤ n ∧ (h = 2*n+1 ∨ h = 2*n+2) :=
  ⟨(h-1)/2,by omega,by omega⟩

lemma twos_eval (n k : ℕ) (g : ℝ) :
    (twos k).denoteF (shift ((n:ℝ)-12) g) = 2*(n:ℝ)+k := by
  change ((2:ℕ):ℝ)*(((12:ℕ):ℝ)+((n:ℝ)-12))+k = _
  norm_num

lemma var_eval (n : ℕ) (g : ℝ) :
    (var 12 0).denoteF (shift ((n:ℝ)-12) g) = n := by
  change (((12:ℕ):ℝ)+((n:ℝ)-12)) = _
  norm_num

theorem six_win {h : ℕ} (hh : 25 ≤ h) {r : ℝ} (hr : r ≤ 0.7) : MixedAt h 6 r := by
  obtain ⟨n,hn,he⟩ := odd_or_even hh
  have hc : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hs := shift_nn (sub_nonneg.mpr hc) (le_refl 0)
  rcases he with rfl | rfl
  · have ht := signs_eval strip_checks.2.1 hs
    have hf := fine_of_signs (M := 3) (h := 2*(n:ℝ)+1) (p := 8*(n:ℝ)+10)
      (q := 32*(n:ℝ)^2+76*n+30) (dn := drift c (2*(n:ℝ)+1)) le_rfl (by linarith)
      (by positivity) (by
        intro i hi
        have hr := ht i hi
        change 0 ≤ nums c ((3:ℕ):ℝ) ((twos 1).denoteF _)
          (((8:ℕ):ℝ)*((var 12 0).denoteF _)+((10:ℕ):ℝ))
          (((32:ℕ):ℝ)*((var 12 0).denoteF _)^2+((76:ℕ):ℝ)*((var 12 0).denoteF _)+((30:ℕ):ℝ))
          false (drift c ((twos 1).denoteF _)) i at hr
        rw [twos_eval,var_eval] at hr
        exact_mod_cast hr)
    rw [← (Box.six n).1,drift_eq'] at hf
    intro q
    apply fine_win (by omega) (by norm_num) (by decide) hr
    norm_num at hf ⊢
    exact hf
  · have ht := signs_eval strip_checks.2.2.1 hs
    have hf := fine_of_signs (M := 3) (h := 2*(n:ℝ)+2) (p := 2)
      (q := 8*(n:ℝ)+13) (dn := drift c (2*(n:ℝ)+2)) le_rfl (by linarith)
      (by positivity) (by
        intro i hi
        have hr := ht i hi
        change 0 ≤ nums c ((3:ℕ):ℝ) ((twos 2).denoteF _) ((2:ℕ):ℝ)
          (((8:ℕ):ℝ)*((var 12 0).denoteF _)+((13:ℕ):ℝ))
          false (drift c ((twos 2).denoteF _)) i at hr
        rw [twos_eval,var_eval] at hr
        exact_mod_cast hr)
    rw [← (Box.six n).2,drift_eq'] at hf
    intro q
    apply fine_win (by omega) (by norm_num) (by decide) hr
    norm_num at hf ⊢
    exact hf

theorem eight_win {h : ℕ} (hh : 25 ≤ h) {r : ℝ} (hr : r ≤ 0.7) : MixedAt h 8 r := by
  obtain ⟨n,hn,he⟩ := odd_or_even hh
  have hc : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hs := shift_nn (sub_nonneg.mpr hc) (le_refl 0)
  rcases he with rfl | rfl
  · have ht := signs_eval strip_checks.2.2.2.1 hs
    obtain ⟨e,p⟩ := x_frac (M := 4) (h := 2*(n:ℝ)+1) (n := 5) (d := 2) (by norm_num)
      (Box.den_pos le_rfl (by linarith) (by norm_num))
    have hf := fine_of_signs (M := 4) (h := 2*(n:ℝ)+1) (p := xN c 4 (2*(n:ℝ)+1) 5 2) (dn := drift c (2*(n:ℝ)+1))
      (by norm_num) (by linarith) p (by
        intro i hi
        have hr := ht i hi
        change 0 ≤ nums c ((4:ℕ):ℝ) ((twos 1).denoteF _)
          (xN c ((4:ℕ):ℝ) ((twos 1).denoteF _) ((5:ℕ):ℝ) ((2:ℕ):ℝ))
          (xD c ((4:ℕ):ℝ) ((twos 1).denoteF _) ((5:ℕ):ℝ) ((2:ℕ):ℝ))
          false (drift c ((twos 1).denoteF _)) i at hr
        rw [twos_eval,Nat.cast_one] at hr
        exact hr)
    rw [← e,← (Box.four n).1,drift_eq'] at hf
    intro q
    apply fine_win (by omega) (by norm_num) (by decide) hr
    norm_num at hf ⊢
    exact hf
  · have ht := signs_eval strip_checks.2.2.2.2 hs
    obtain ⟨e,p⟩ := x_frac (M := 4) (h := 2*(n:ℝ)+2) (n := -5) (d := 2) (by norm_num)
      (Box.den_pos le_rfl (by linarith) (by norm_num))
    have hf := fine_of_signs (M := 4) (h := 2*(n:ℝ)+2) (p := xN c 4 (2*(n:ℝ)+2) (-5) 2) (dn := drift c (2*(n:ℝ)+2))
      (by norm_num) (by linarith) p (by
        intro i hi
        have hr := ht i hi
        change 0 ≤ nums c ((4:ℕ):ℝ) ((twos 2).denoteF _)
          (xN c ((4:ℕ):ℝ) ((twos 2).denoteF _) (((0:ℕ):ℝ)-((5:ℕ):ℝ)) ((2:ℕ):ℝ))
          (xD c ((4:ℕ):ℝ) ((twos 2).denoteF _) (((0:ℕ):ℝ)-((5:ℕ):ℝ)) ((2:ℕ):ℝ))
          false (drift c ((twos 2).denoteF _)) i at hr
        rw [twos_eval,show ((0:ℕ):ℝ)-((5:ℕ):ℝ) = -5 by norm_num] at hr
        exact hr)
    rw [← e,← (Box.four n).2,drift_eq'] at hf
    intro q
    apply fine_win (by omega) (by norm_num) (by decide) hr
    norm_num at hf ⊢
    exact hf

end
end Halfspace.Two.Form
