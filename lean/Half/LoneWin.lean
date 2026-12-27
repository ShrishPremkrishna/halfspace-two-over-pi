import Half.LoneBounds
import Half.MixedFour

/-! # One two and any even number of lights from four on -/
namespace Halfspace.Two.Lone
open Real
noncomputable section

private lemma pi_bound : 2/π ≤ (2:ℝ)/3.14159265 :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20])

lemma win6 : MixedWin 1 6 := by
  apply win (ρ := twoRadius (4*1+6)) (r := 2) (t := 0.6) (by decide) (by norm_num) (by norm_num)
    (by norm_num [gamma]) test6 (by norm_num [twoRadius])
  rw [sqrt_lt' (by norm_num [mass,Y.pn,Nat.choose])]
  norm_num [mass,Y.pn,Nat.choose]
  linarith [pi_bound]

lemma win8 : MixedWin 1 8 := by
  apply win (ρ := twoRadius (4*1+8)) (r := 3) (t := 0.6) (by decide) (by norm_num) (by norm_num)
    (by norm_num [gamma]) test8 (by norm_num [twoRadius])
  rw [sqrt_lt' (by norm_num [mass,Y.pn,Nat.choose])]
  norm_num [mass,Y.pn,Nat.choose]
  linarith [pi_bound]

lemma win10 : MixedWin 1 10 := by
  apply win (ρ := twoRadius (4*1+10)) (r := 4) (t := 0.6) (by decide) (by norm_num) (by norm_num)
    (by norm_num [gamma]) test10 (by norm_num [twoRadius])
  rw [sqrt_lt' (by norm_num [mass,Y.pn,Nat.choose])]
  norm_num [mass,Y.pn,Nat.choose]
  linarith [pi_bound]

/-- Retain the positive square of the linearization error. -/
private lemma wallis_gap {m P : ℝ} (hm : 12 ≤ m) (hp : 0 < P)
    (hw : 2/π ≤ (m+1/2+1/(8*m+4))*P^2) :
    √((4+m+(1/√2)^2)*(2/π)) < (m+2)*P+1/√2*(P*m/(m+2)*threshold m) := by
  let X := m+2.5
  let z := 4-(m+4.5)/(8*m+4)
  have hm' : 0 < m := by linarith
  have hx : 0 < X := by unfold X; positivity
  have hz : 0 < z := by
    unfold z; rw [sub_pos,div_lt_iff₀ (by positivity)]; linarith
  have hn : 0 < numR m := by
    unfold numR; apply mul_pos _ (by positivity); nlinarith
  have hd : 0 < denR m := by unfold denR; positivity
  have ht : 0 < threshold m := by unfold threshold; positivity
  rw [sqrt_lt' (by positivity)]
  have he : (m+2)*P+1/√2*(P*m/(m+2)*threshold m) = P*(X-z/(2*X)) := by
    unfold threshold numR denR X z
    field_simp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have h1 : (m+4.5)*(m+1/2+1/(8*m+4)) = X^2-z := by
    unfold X z
    field_simp
    ring
  have h2 : (X-z/(2*X))^2 = X^2-z+(z/(2*X))^2 := by field_simp; ring
  rw [he,mul_pow,h2,div_pow,one_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show 4+m+1/2 = m+4.5 by ring]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [← mul_assoc,h1,mul_comm (X^2-z)]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) (by positivity)

lemma win_large_at {r : ℕ} (hr : 12 ≤ r+r+2) : MixedAt 1 (r+r+2) 0.7 := by
  have hm : (12:ℝ) ≤ (↑(r+r+2:ℕ):ℝ) := by exact_mod_cast hr
  apply win (t := 1/√2) (by omega) (by norm_num) (by norm_num)
    (gamma_pos hm) (large_test hm)
  · rw [le_div_iff₀ (by positivity)]
    have : √(2:ℝ) ≤ 1.42 := by rw [sqrt_le_iff]; norm_num
    linarith
  · rw [Nat.cast_one,mul_one,mass]
    exact wallis_gap hm (Y.pn_pos _) (Y.pn_wallis ⟨r+1,by omega⟩ (by omega))

end
end Halfspace.Two.Lone

namespace Halfspace.Two
theorem mixed_one {m : ℕ} (hm : 4 ≤ m) (he : Even m) : MixedWin 1 m := by
  obtain ⟨k,hk⟩ := he
  rcases (show m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 10 ∨ 12 ≤ m by omega) with h|h|h|h|h
  · exact h.symm ▸ mixed_one_four
  · exact h.symm ▸ Lone.win6
  · exact h.symm ▸ Lone.win8
  · exact h.symm ▸ Lone.win10
  · rw [show m = (k-1)+(k-1)+2 by omega]
    exact MixedAt.mono (Lone.win_large_at (by omega)) (twoRadius_le _)

end Halfspace.Two
