import Half.LightSupport
import Half.MixedNull

/-! # Any positive number of twos and two ones

At both radii use length 1 when h is even and .81 when h is odd.
The extra margin in the Wallis comparison avoids a short odd-ray split. -/
namespace Halfspace.Two.Lights
open Real Finset G Y
noncomputable section
variable {h : ℕ}

lemma ratio_even {I J m : ℝ} (hm : 2 ≤ m) (hi : I = 0 ∨ 2 ≤ |I|) (hj : |J| ≤ 2) :
    (I-m*J)^2 ≤ (m+2*m^2)*(2*I+J)^2 := by
  have h : |I-m*J| ≤ (m+1)*|2*I+J| := by
    rcases hi with hl|hl
    · rw [hl,mul_zero,zero_add,zero_sub,abs_neg,abs_mul,abs_of_pos (by linarith : 0 < m)]
      linarith [abs_nonneg J]
    have hx : |I| ≤ |2*I+J| := by
      have hsub := abs_sub (2*I+J) J
      rw [add_sub_cancel_right,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hsub
      linarith
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_pos (by linarith : 0 < m)]
    linarith [mul_le_mul_of_nonneg_left (hj.trans (hl.trans hx)) (by linarith : 0 ≤ m)]
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_abs] at hp
  apply hp.trans
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

lemma wallis_even {m p : ℝ} (hm : 2 ≤ m) (hp : 0 < p)
    (hw : 2/π ≤ (m+1/2+1/(8*m+4))*p^2) :
    √((4*m+2+1^2)*(2/π)) < (2*m+1)*p+1*(p/3) := by
  have : 0 < m := by linarith
  rw [sqrt_lt' (by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [show (2*m+1)*p+1*(p/3) = (2*m+1+1/3)*p by ring,mul_pow,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  field_simp
  nlinarith [sq_nonneg (m-2)]

lemma wallis_odd {m p : ℝ} (hm : 2 ≤ m) (hp : 0 < p)
    (hw : 2/π ≤ (m+1/2+1/(8*m+4))*p^2) :
    √((4*m-2+0.81^2)*(2/π)) < 2*m*p+0.81*(p/2*(5/12)) := by
  have : 0 < m := by linarith
  rw [sqrt_lt' (by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (by linarith))
  rw [show 2*m*p+0.81*(p/2*(5/12)) = (2*m+0.81*5/24)*p by ring,mul_pow,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  field_simp
  nlinarith [sq_nonneg (m-2)]

lemma even_win (hh : 0 < h) (he : Even h) : MixedAt h 2 0.7 := by
  have hn : 2 ≤ h := by obtain ⟨j,hj⟩ := he; omega
  have hm : (2:ℝ) ≤ h := by exact_mod_cast hn
  let d := fun _ : Fin h => (1:ℝ)
  let e := fun _ : Fin 2 => -(h:ℝ)
  have hd : dot d d + dot e e = h+2*(h:ℝ)^2 := by simp [d,e,dot]; ring
  apply mixed_null hh (by decide) (by decide) d e (by rw [hd]; positivity)
    (by simp [d,e]) 1 1 (pn h/3) (by norm_num) (by norm_num) (by norm_num)
  · intro x y
    have hj : |total y| ≤ 2 := by
      rw [total,lin,Fin.sum_univ_two,one_mul,one_mul]
      exact (abs_add_le _ _).trans (by rw [abs_sg,abs_sg]; norm_num)
    have hul : lin e y = -(h:ℝ)*total y := by
      simp only [e,total,lin,mul_sum,one_mul]
    rw [hd,hul,one_mul,neg_mul,← sub_eq_add_neg]
    exact ratio_even hm (even_gap he x) hj
  · intro q v u b g hdu
    simp only [d,e,dot,one_mul,← mul_sum] at hdu
    have h0 : ∑ i, u i = 0 := by
      apply mul_left_cancel₀ (show 2*(h:ℝ)+1 ≠ 0 by positivity)
      rw [mul_zero]
      linarith only [hdu,g.perp]
    have h1 : ∑ i, v i = 0 := by rw [h0,mul_zero,add_zero] at hdu; exact hdu
    push_cast
    exact even_support hh he v u b g h1 h0
  · rw [even_mean hh he]
    push_cast
    exact wallis_even hm (pn_pos _) (pn_wallis he hn)

lemma odd_win (hh : 0 < h) (he : Odd h) : MixedAt h 2 0.7 := by
  let d := fun _ : Fin h => (0:ℝ)
  let e : Fin 2 → ℝ := ![1,-1]
  have hd : dot d d+dot e e = 2 := by norm_num [dot,d,e,Fin.sum_univ_two]
  apply mixed_null hh (by decide) (by decide) d e (by rw [hd]; norm_num)
    (by norm_num [d,e,Fin.sum_univ_two]) (1/2) 0.81 (pn (h+1)/2*(5/12))
    (by norm_num) (by norm_num) (by norm_num)
  · intro x y
    have h1 : 1 ≤ total x ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num) (odd_gap he x) 2
      rwa [sq_abs,one_pow] at h
    rw [hd,show lin d x = 0 by simp [d,lin],zero_add,value]
    have hj : total y = sg (y 0) + sg (y 1) := by simp [total,lin,Fin.sum_univ_two]
    rw [hj,lin,Fin.sum_univ_two]
    cases h0 : y 0 <;> cases h2 : y 1 <;> norm_num [sg,e] <;> nlinarith [sq_nonneg (total x-1),
      sq_nonneg (total x+1)]
  · intro q v u b g hdu
    have h1 : u 0 = u 1 := by
      norm_num [d,e,dot,Fin.sum_univ_two] at hdu
      linarith
    push_cast
    exact odd_support hh he v u b g h1
  · have h' : Even (h+1) := by obtain ⟨j,rfl⟩ := he; exact ⟨j+1,by omega⟩
    have h1 : 2 ≤ h+1 := by omega
    have hw := wallis_odd (by exact_mod_cast h1 : (2:ℝ) ≤ (↑(h+1:ℕ):ℝ)) (pn_pos _)
      (pn_wallis h' h1)
    rw [(odd_mean he).1]
    push_cast at hw ⊢
    rwa [show 4*(h:ℝ)+2 = 4*(h+1)-2 by ring]

end
end Halfspace.Two.Lights

namespace Halfspace.Two

theorem mixed_two_lights_at {h : ℕ} (hh : 0 < h) : MixedAt h 2 0.7 := by
  rcases Nat.even_or_odd h with he|he
  · exact Lights.even_win hh he
  · exact Lights.odd_win hh he

theorem mixed_two_lights {h : ℕ} (hh : 0 < h) : MixedWin h 2 :=
  MixedAt.mono (mixed_two_lights_at hh) (twoRadius_le _)

end Halfspace.Two
