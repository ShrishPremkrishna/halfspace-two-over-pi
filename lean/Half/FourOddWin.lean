import Half.FourOddRows
import Half.FourOddMean

/-! # Four ones and any odd heavy count from three on -/
namespace Halfspace.Two.FourOdd
open Real Finset G Y
noncomputable section
variable {h q : ℕ}

lemma energy (hh : 3 ≤ h) (v : Fin h → ℝ) (u : Fin 4 → ℝ) (b : Fin q → ℝ)
    (g : Groups v u b) :
    δ v u ^ 2 * h / (h+1:ℝ) + dot (G.centered v) (G.centered v) +
      dot (G.centered u) (G.centered u) + dot b b = 1 := by
  have hx := g.energy (by omega) (by decide)
  push_cast at hx
  rwa [show δ v u ^ 2 * h / (h+1:ℝ) = δ v u ^ 2 * h * 4 / (4*h+4:ℝ) by field_simp]

lemma support (hh : 3 ≤ h) (he : Odd h) (v : Fin h → ℝ) (u : Fin 4 → ℝ) (b : Fin q → ℝ)
    (g : Groups v u b) : pn (h+1)/4 ≤ tieAbs v u b := by
  have hB := add_nonneg (dot_self_nonneg (G.centered v)) (dot_self_nonneg b)
  have hn : (∑ i, (shift u i-μ v)^2)/4 = δ v u ^ 2 + dot (G.centered u) (G.centered u) := by
    simp only [shift,δ,G.centered,μ,dot_self_eq,Fin.sum_univ_succ,univ_eq_empty,sum_empty]
    push_cast
    ring
  have hx : δ v u ^ 2 * h / (h+1:ℝ) ≤ δ v u ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (δ v u)]
  have hs := concentrate (fun i => row v b (shift u i)) (fun i => shift u i-μ v)
    (√((dot (G.centered v) (G.centered v)+dot b b)/3)) (sqrt_nonneg _)
    (fun i => (row_bounds hh he v b _).2) (fun i => (row_bounds hh he v b _).1)
    (by rw [hn,sq_sqrt (div_nonneg hB (by norm_num))]; linarith only [hx,energy hh v u b g])
  have hi (i : Fin 4) : tieAbs v (fun _ : Fin 2 => shift u i/2) b =
      pn (h+1)/2 * row v b (shift u i) := by
    rw [Lights.odd_tie he,show shift u i/2 + shift u i/2 = shift u i by ring]
    rfl
  rw [odd_ties he]
  simp only [hi,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hs (pn_pos (h+1)).le]

lemma slope (hh : 3 ≤ h) (he : Odd h) {c : ℝ} (hc : 0 ≤ c)
    (hcost : 1 ≤ 4*c^2*h*(h+1:ℝ)) : SlopeBound h 4 (pn (h+1)/2*(1/2-c)) := by
  intro q v u b g
  have hd : δ v u ^ 2 * h / (h+1:ℝ) ≤ 1 := by
    linarith only [energy hh v u b g,dot_self_nonneg (G.centered v),
      dot_self_nonneg (G.centered u),dot_self_nonneg b]
  rw [div_le_iff₀ (by positivity)] at hd
  have hl : -δ v u ≤ 2*c*(h+1:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ (by exact_mod_cast (show 0 < h by omega) : (0:ℝ)<h)
    linarith only [hd,mul_le_mul_of_nonneg_right hcost (by positivity : (0:ℝ) ≤ h+1)]
  rw [(moments he).1,(moments he).2]
  push_cast
  have ht : ((h+0.25 : ℝ)*pn (h+1)-2*h*((2*h+2.5)*pn (h+1))/(4*h+4:ℝ)) =
      pn (h+1)/(4*(h+1:ℝ)) := by field_simp; ring
  rw [ht]
  have hk := mul_le_mul_of_nonneg_left hl (show 0 ≤ pn (h+1)/(4*(h+1:ℝ)) from
    div_nonneg (pn_pos _).le (by positivity))
  rw [show pn (h+1)/(4*(h+1:ℝ))*(2*c*(h+1:ℝ)) = pn (h+1)*c/2 by field_simp; ring] at hk
  linarith only [hk,support hh he v u b g]

lemma compare {n p t c : ℝ} (hp : 0 < p) (ht : 0 < t) (hn : 4 ≤ n) (hc : c < 1/2)
    (hw : 2/π ≤ (n+1/2+1/(8*n+4))*p^2)
    (hk : (n=4 ∧ t=0.6 ∧ c=0.1444) ∨ (6 ≤ n ∧ t=0.7 ∧ c=0.1)) :
    √((4*n+t^2)*(2/π)) < (2*n+0.5)*p+t*(p/2*(1/2-c)) := by
  have : 0 < n := by linarith
  have : 0 < 1/2-c := by linarith
  rw [sqrt_lt' (by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [show (2*n+0.5)*p+t*(p/2*(1/2-c)) = (2*n+0.5+t/2*(1/2-c))*p by ring,
    mul_pow,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  rcases hk with ⟨rfl,rfl,rfl⟩|⟨hn',rfl,rfl⟩
  · norm_num
  · field_simp
    nlinarith [sq_nonneg (n-6)]

theorem wide (hh : 3 ≤ h) (he : Odd h) : MixedAt h 4 (if h ≤ 4 then 0.6 else 0.7) := by
  have he' : Even (h+1) := by obtain ⟨m,rfl⟩ := he; exact ⟨m+1,by omega⟩
  have hw := pn_wallis he' (by omega)
  have hr : (3:ℝ) ≤ h := by exact_mod_cast hh
  push_cast at hw
  rcases (show h = 3 ∨ 5 ≤ h by obtain ⟨m,hm⟩ := he; omega) with h3|h5
  · apply mixed_radial_at (by omega) (by decide) (t := 0.6) (by norm_num [h3])
      (slope hh he (c := 0.1444) (by norm_num) (by norm_num [h3]))
    rw [(moments he).1]
    push_cast
    rw [show 4*(h:ℝ)+4 = 4*(h+1) by ring,show 2*(h:ℝ)+2.5=2*(h+1)+0.5 by ring]
    exact compare (pn_pos _) (by norm_num) (by linarith) (by norm_num) hw (Or.inl (by norm_num [h3]))
  · have hr' : (5:ℝ) ≤ h := by exact_mod_cast h5
    apply mixed_radial_at (by omega) (by decide) (t := 0.7) (by split <;> norm_num)
      (slope hh he (c := 0.1) (by norm_num) (by nlinarith))
    rw [(moments he).1]
    push_cast
    rw [show 4*(h:ℝ)+4 = 4*(h+1) by ring,show 2*(h:ℝ)+2.5=2*(h+1)+0.5 by ring]
    exact compare (pn_pos _) (by norm_num) (by linarith) (by norm_num) hw (Or.inr ⟨by linarith,rfl,rfl⟩)

theorem win (hh : 3 ≤ h) (he : Odd h) : MixedWin h 4 := by
  apply MixedAt.mono (wide hh he)
  split_ifs with h4
  · have hh4 : (h:ℝ) ≤ 4 := by exact_mod_cast h4
    push_cast
    rw [twoRadius,ite_eq_right (by linarith)]
  · exact twoRadius_le _

end
end Halfspace.Two.FourOdd
