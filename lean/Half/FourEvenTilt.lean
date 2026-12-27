import Half.FourEvenMean
import Half.MixedTilt

/-! # Uniform endpoints and switch safety for the four-light tilt -/
namespace Halfspace.Two.FourEven
open Real Finset G Y
noncomputable section
variable {h : ℕ} {g : ℝ}

lemma lower (hh : 2 ≤ h) (he : Even h) (hg : 0 < g) (hg' : g^2*h = h+1) :
    0.1016*pn h ≤ g*(tieFirst h 4 - |offMean h 4-2*h*twoMean h 4/(4*h+4 : ℝ)|) := by
  obtain ⟨h1,h2,h3⟩ := moments (by omega) he
  rw [h1,h2,h3]
  have hp := pn_pos h
  have hdr : h*pn h-pn h*h/(4*(h+2 : ℝ))-2*h*((2*h+1.5)*pn h)/(4*h+4 : ℝ) =
      h*pn h/(4*(h+1:ℝ)*(h+2 : ℝ)) := by field_simp; ring
  rw [hdr,abs_of_nonneg (by positivity)]
  have heq : g*(pn h*h/(4*(h+2 : ℝ))-h*pn h/(4*(h+1:ℝ)*(h+2 : ℝ))) =
      g*h^2/(4*(h+1:ℝ)*(h+2 : ℝ))*pn h := by field_simp; ring
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [le_div_iff₀ (by positivity)]
  rcases hh.eq_or_lt with h2|h2
  · subst h
    push_cast at hg' ⊢
    nlinarith
  · have hn : (3:ℝ) ≤ h := by exact_mod_cast h2
    have hg1 : 1 ≤ g := by
      by_contra! h0
      nlinarith only [hg',mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hg.le h0.le 2) (Nat.cast_nonneg (α := ℝ) h)]
    nlinarith only [mul_le_mul_of_nonneg_right hg1 (sq_nonneg (h:ℝ)),hn,sq_nonneg ((h:ℝ)-3)]

lemma light_values (y : Cube 4) :
    |total y| ≤ 4 ∧ (total y = 0 ∨ total y = 2 ∨ total y = -2 ∨ total y = 4 ∨ total y = -4) := by
  rw [total,lin_one]
  set k := #{i | y i = true}
  have hk : k ≤ 4 := by simpa using card_le_univ (univ.filter fun i => y i = true)
  interval_cases k <;> norm_num

lemma gap (x : Cube h) (y : Cube 4) (hx : value x y ≠ 0) :
    2 ≤ |value x y| := by
  have hi : ∃ k : ℤ, value x y = 2*(k:ℝ) := by
    rw [value,total,lin_one,total,lin_one]
    exact ⟨2*(#{i | x i = true}:ℤ)-h+#{i | y i = true}-2,by push_cast; ring⟩
  obtain ⟨k,hk⟩ := hi
  rw [hk] at hx ⊢
  have h0 : k ≠ 0 := by rintro rfl; simp at hx
  have h1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |k| by rw [le_abs]; omega)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

lemma safe (hh : 2 ≤ h) (he : Even h) (hg : 0 < g) (hg' : g^2*h = h+1)
    (x : Cube h) (y : Cube 4) (hx : value x y ≠ 0) :
    (if h ≤ 4 then (0.6:ℝ) else 0.7)*(g * |total x-2*h/(4*h+4:ℝ)*value x y|) ≤ 0.85*|value x y| := by
  have hc := gap x y hx
  have hj := (light_values y).1
  rcases hh.eq_or_lt with h2|h2
  · subst h
    have hi : |total x| ≤ 2 := by
      rw [total,lin,Fin.sum_univ_two,one_mul,one_mul]
      exact (abs_add_le _ _).trans (by rw [abs_sg,abs_sg]; norm_num)
    have hb : |total x-2*(2:ℝ)/(4*2+4)*value x y| ≤ |value x y| := by
      rw [abs_le]
      unfold value at hc ⊢
      rcases le_abs.mp hc with h|h
      · rw [abs_of_pos (by linarith : 0 < 2*total x+total y)]
        constructor <;> linarith [abs_le.mp hi,abs_le.mp hj]
      · rw [abs_of_neg (by linarith : 2*total x+total y < 0)]
        constructor <;> linarith [abs_le.mp hi,abs_le.mp hj]
    push_cast at hg' ⊢
    have h1 : g ≤ 1.3 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hb hg.le,
      mul_le_mul_of_nonneg_right h1 (abs_nonneg (value x y)),hc]
  have h4 : 4 ≤ h := by obtain ⟨k,hk⟩ := he; omega
  have hr : (4:ℝ) ≤ h := by exact_mod_cast h4
  have hratio : |total x-2*h/(4*h+4:ℝ)*value x y| ≤ 1.1*|value x y| := by
    have hv : total x-2*h/(4*h+4:ℝ)*value x y = (1/(2*(h+1:ℝ)))*value x y-total y/2 := by
      rw [value]; field_simp; ring
    rw [hv]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/(2*(h+1:ℝ))),abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hs : 1/(2*(h+1:ℝ)) ≤ 0.1 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (value x y)),hc,hj]
  have hk : (if h ≤ 4 then (0.6:ℝ) else 0.7)*g ≤ 0.77 := by
    rcases h4.eq_or_lt with h4|h4
    · subst h
      rw [ite_eq_left (by decide : 4 ≤ 4)]
      push_cast at hg'; nlinarith
    · have h6 : 6 ≤ h := by obtain ⟨k,hk⟩ := he; omega
      have hr6 : (6:ℝ) ≤ h := by exact_mod_cast h6
      have h1 : g ≤ 1.1 := by
        by_contra! h0
        nlinarith only [hg',hr6,mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) h0.le 2) (Nat.cast_nonneg (α := ℝ) h)]
      rw [ite_eq_right (by omega : ¬ h ≤ 4)]
      linarith only [h1]
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  linarith only [hratio,hc]

end
end Halfspace.Two.FourEven
