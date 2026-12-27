import Half.LoneWin

/-! # One two with eight or ten ones at the larger radii

The same support comparison with other splitting weights. The group
coefficient is cut into short intervals before taking coefficients. -/
namespace Halfspace.Two.Lone
open Real Halfspace.Two.Poly Lean.Grind.CommRing
noncomputable section

def piece (m Q R l h : ℕ) := box (.natCast m) (.natCast Q)
  (.mul (.natCast 141422) (.natCast R)) (.natCast 1000) l h
def pieces (m Q R : ℕ) : Bool :=
  (List.range 10).all fun i => check (piece m Q R (10*i) (10*i+10))

set_option maxRecDepth 100000 in
theorem eight_pieces : pieces 8 7 553 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ten_pieces : pieces 10 5 587 = true := by decide +kernel

lemma pieces_pass {m Q R : ℕ} (hs : pieces m Q R = true) :
    Pass m Q (141422*R) 1000 0 100 := by
  intro c A F h0 h1 hA hF hZ
  obtain ⟨i,hi,hl,hh⟩ : ∃ i : ℕ, i < 10 ∧ ((10*i:ℕ):ℝ) ≤ 100*c ∧ 100*c ≤ ((10*i+10:ℕ):ℝ) := by
    rcases h1.eq_or_lt with h | h
    · exact ⟨9,by norm_num,by rw [h]; norm_num,by rw [h]; norm_num⟩
    · refine ⟨⌊100*c/10⌋₊,?_,?_,?_⟩
      · rw [Nat.floor_lt (by positivity)]; push_cast; linarith
      · have := Nat.floor_le (show 0 ≤ 100*c/10 by positivity)
        push_cast; linarith
      · have := Nat.lt_floor_add_one (100*c/10)
        push_cast; linarith
  have hb := List.all_eq_true.mp hs i (List.mem_range.mpr hi)
  have hp : Pass m Q (141422*R) 1000 (10*i:ℕ) (10*i+10:ℕ) := by
    apply box_sound hb (by omega) (le_refl 0)
    intro s t u v
    exact ⟨rfl,rfl,rfl,rfl⟩
  exact hp c A F hl hh hA hF hZ

lemma eight_test : Test 8 1 0.553 := by
  have hp := pieces_pass eight_pieces
  norm_num at hp
  apply test_of_pass (den := 1000) (h := 100) (by norm_num) (by norm_num [gamma]) (by norm_num) _
    (by norm_num) (by norm_num) (by norm_num; exact hp)
  rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 0.553),sqrt_le_iff]
  norm_num

lemma ten_test : Test 10 (5/7) 0.587 := by
  have hp := pieces_pass ten_pieces
  norm_num at hp
  apply test_of_pass (den := 1000) (h := 100) (by norm_num) (by norm_num [gamma]) (by norm_num) _
    (by norm_num) (by norm_num) (by norm_num; exact hp)
  rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 0.587),sqrt_le_iff]
  norm_num

lemma close_pi : 2/π ≤ (2:ℝ)/3.14159265358 :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20])

theorem extra8 : MixedAt 1 8 0.654 := by
  apply win (r := 3) (t := 0.654) (by decide) (by norm_num) (by norm_num)
    (by norm_num [gamma]) eight_test le_rfl
  rw [sqrt_lt' (by norm_num [mass,Y.pn,Nat.choose])]
  norm_num [mass,Y.pn,Nat.choose]
  linarith [close_pi]

theorem extra10 : MixedAt 1 10 0.7 := by
  apply win (r := 4) (t := 0.7) (by decide) (by norm_num) (by norm_num)
    (by norm_num [gamma]) ten_test le_rfl
  rw [sqrt_lt' (by norm_num [mass,Y.pn,Nat.choose])]
  norm_num [mass,Y.pn,Nat.choose]
  linarith [close_pi]

end
end Halfspace.Two.Lone
