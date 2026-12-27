import Half.LoneGap

/-! # Convert the six polynomial comparisons to scalar tests -/
namespace Halfspace.Two.Lone
open Real
noncomputable section

lemma test_of_pass {m q R num den h : ℝ}
    (hm : 0 < m) (hg : 0 < gamma m q) (hd : 0 < den)
    (hR : √2 * R ≤ num / (100000*den))
    (hh : h ≤ 100) (hj : R ≤ h/100*(1-2/(m+4)))
    (hp : Pass m (7*q) num den 0 h) : Test m q R := by
  intro A F c U hA hF hc hcU he B hb ht
  rcases le_or_gt h (100*c) with hc'|hc'
  · have hw : 0 ≤ 1-2/(m+4) := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity)]; linarith
    apply hj.trans
    apply le_trans (mul_le_mul_of_nonneg_right (show h/100 ≤ c by linarith) hw)
    rw [mul_sub,mul_one,← mul_div_assoc,mul_comm c]
    exact sub_le_sub hcU le_rfl
  have hZ : 0 < A+F := by
    have hh' : c^2 ≤ 1 := by nlinarith [show c ≤ 1 by linarith]
    have h1 : m*c^2/(m+4) < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hh' hm.le]
    linarith
  obtain ⟨W,hW,hg'⟩ := hp c A F (by positivity) hc'.le hA hF hZ
  rw [gap_factor hm hg hd num W A F c he] at hg'
  have hpos : 0 < (7*((m+4)*W^2*(A+F)))^3 * (4*(49*gamma m q)*m) * (m+4) *
      (100000*den)^2 := by positivity
  have hgap := sub_pos.mp (pos_of_mul_pos_right hg' hpos.le)
  by_contra! h
  have hsq : 2*U^2 ≤ target m num den c ^ 2 := by
    have hs : √2 ≤ (1.41422:ℝ) := by rw [sqrt_le_iff]; norm_num
    have h₁ := mul_le_mul_of_nonneg_left h.le (sqrt_nonneg 2)
    have h₂ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*c by positivity)) (show 0 ≤ m+4 by positivity)
    have h₃ : √2 * U ≤ target m num den c := by
      unfold target
      rw [mul_sub,← mul_div_assoc] at h₁
      simp only [div_eq_mul_inv] at h₁ h₂ hR ⊢
      linarith only [h₁,h₂,hR]
    have h₄ := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (hc.trans hcU)) h₃ 2
    rwa [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h₄
  exact hgap.not_ge (ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub hsq le_rfl) hb) (sq_nonneg _)))

lemma test6 : Test 6 1 0.485 := by
  have hp := fixed_pass (by decide) six
  norm_num at hp
  apply test_of_pass (den := 1000) (h := 61) (by norm_num) (by norm_num [gamma]) (by norm_num) _
    (by norm_num) (by norm_num) (by norm_num; exact hp)
  rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 0.485),sqrt_le_iff]
  norm_num

lemma test8 : Test 8 (4/7) 0.539 := by
  have hp := fixed_pass (by decide) eight
  norm_num at hp
  apply test_of_pass (den := 1000) (h := 100) (by norm_num) (by norm_num [gamma]) (by norm_num) _
    (by norm_num) (by norm_num) (by norm_num; exact hp)
  rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 0.539),sqrt_le_iff]
  norm_num

lemma test10 : Test 10 (4/7) 0.573 := by
  have hp := fixed_pass (by decide) ten
  norm_num at hp
  apply test_of_pass (den := 1000) (h := 100) (by norm_num) (by norm_num [gamma]) (by norm_num) _
    (by norm_num) (by norm_num) (by norm_num; exact hp)
  rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 0.573),sqrt_le_iff]
  norm_num

def threshold (m : ℝ) := numR m / denR m / √2

lemma gamma_pos {m : ℝ} (hm : 12 ≤ m) : 0 < gamma m (4/7) := by
  unfold gamma
  nlinarith [sq_nonneg (m-12)]

lemma large_test {m : ℝ} (hm : 12 ≤ m) : Test m (4/7) (threshold m) := by
  have hm' : 0 < m := by linarith
  have hd : 0 < denR m := by unfold denR; positivity
  apply test_of_pass (h := 100) (num := 100000*numR m) hm' (gamma_pos hm) hd _ (by norm_num)
  · unfold threshold
    have h : numR m / denR m ≤ 1 := by
      rw [div_le_iff₀ hd]
      unfold numR denR
      nlinarith
    have h' : 1 / √(2:ℝ) ≤ 0.8 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1.4:ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    apply le_trans (div_le_div_of_nonneg_right h (sqrt_nonneg _))
    apply h'.trans
    have h1 : 2/(m+4) ≤ 0.2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · norm_num
    intro c A F hl hh hA hF hZ
    rcases le_or_gt (100*c) 50 with h|h
    · exact tail_pass hm (by decide) box₁ c A F (by simpa using hl) (by simpa using h) hA hF hZ
    rcases le_or_gt (100*c) 75 with h'|h'
    · exact tail_pass hm (by decide) box₂ c A F (by simpa using h.le) (by simpa using h') hA hF hZ
    exact tail_pass hm (by decide) box₃ c A F (by simpa using h'.le) (by simpa using hh) hA hF hZ
  · unfold threshold
    field_simp
    exact le_rfl

end
end Halfspace.Two.Lone
