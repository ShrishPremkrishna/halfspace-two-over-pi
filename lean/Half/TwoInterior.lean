import Half.MatrixTwo
import Half.MatrixStrips
import Half.TwoContacts

/-! # Every profile of twos and ones with at least two twos and six ones -/
namespace Halfspace.Two.Form

theorem upper_win {h m : ℕ} (hh : 3 ≤ h) (hm : 6 ≤ m) (he : Even m) {r : ℝ} (hr : r ≤ 0.7) :
    MixedAt h m r := by
  have h2 : 2*(m/2) = m := Nat.mul_div_cancel' he.two_dvd
  intro q
  by_cases hf : far (m/2) h = true
  · simp only [far,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at hf

    rcases hf with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact corner_win c51 c52 (by norm_num) (by norm_num) a b he hr
    · exact corner_win c71 c72 (by norm_num) (by norm_num) a b he hr
    · exact corner_win c101 c102 (by norm_num) (by norm_num) a b he hr
    · exact corner_win c121 c122 (by norm_num) (by norm_num) a b he hr
    · exact corner_win c161 c162 (by norm_num) (by norm_num) a b he hr
    · exact corner_win c301 c302 (by norm_num) (by norm_num) a b he hr
  replace hf : far (m/2) h = false := by simpa using hf
  by_cases hb : h < 25 ∧ m < 160
  · exact finite_win hh hb.1 hm hb.2 he hf hr
  simp only [far,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_false_iff,
    Bool.and_eq_false_iff,decide_eq_false_iff_not] at hf
  rcases (show h=3 ∧ 160 ≤ m ∨ m=6 ∧ 25 ≤ h ∨ m=8 ∧ 25 ≤ h by omega) with
    ⟨rfl,hs⟩ | ⟨rfl,hs⟩ | ⟨rfl,hs⟩
  · exact three_win hs he hr
  · exact six_win hs hr
  · exact eight_win hs hr

end Halfspace.Two.Form

namespace Halfspace.Two.Table

theorem interior : Interior := by
  intro h m hh hm he
  rcases hh.eq_or_lt with rfl | h3
  · by_cases hf : 60 ≤ m
    · exact MixedAt.mono (Form.pair_far hf he (by norm_num : (0:ℝ) ≤ 0.7) le_rfl) (at_most _ _)
    apply MixedAt.mono (Form.pair_near hm (by omega) he)
    apply le_of_eq
    unfold radius milli Form.pairRadius
    split_ifs <;> first | omega | norm_num
  · exact Form.upper_win h3 hm he (at_most _ _)

end Halfspace.Two.Table
