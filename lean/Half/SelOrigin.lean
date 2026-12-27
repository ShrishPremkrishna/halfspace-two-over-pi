import Half.SelHigher
import Half.SelDecreasing
import Half.SelMiddle

/-! # A single origin rectangle

The gain and the correction use opposite moment endpoints. The interval
is open on the left, so a mesh point exactly at the cutoff can use zero
for the product on the whole next rectangle. -/

namespace Halfspace.Two.Sel.Middle
open Real Finset MeasureTheory
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {h b : ℝ}

lemma gain_secant {v w c d : ℝ} (hv : 0 < v) (hw : v ≤ w) (hd : 0 ≤ d) :
    (1-exp (-(c*w+d)))/w ≤ (1-exp (-(c*v+d)))/v := by
  have hp := hv.trans_le hw
  let q := v/w
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := (div_le_one hp).mpr hw
  have hh := convexOn_exp.2 (Set.mem_univ (-(c*w+d))) (Set.mem_univ (-d))
    hq (sub_nonneg.mpr hq') (by ring)
  have he : q*w = v := div_mul_cancel₀ _ hp.ne'
  simp only [smul_eq_mul, show q * -(c*w+d)+(1-q)* -d = -(c*v+d) by
    linear_combination -c*he] at hh
  have hl := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr hd))
    (sub_nonneg.mpr hq')
  have hm : q*(1-exp (-(c*w+d))) ≤ 1-exp (-(c*v+d)) := by linarith only [hh,hl]
  rw [div_le_div_iff₀ hp hv]
  unfold q at hm
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hm
  linarith only [hm]

structure HigherFit (a : Fin n → ℝ) (z d : ℝ) : Prop where
  nonneg : 0 ≤ d
  bound : ∃ m₆ m₈ m₁₀ m₁₂ : ℝ,
    m₆ ≤ ∑ i, a i ^ 6 ∧ m₈ ≤ ∑ i, a i ^ 8 ∧ m₁₀ ≤ ∑ i, a i ^ 10 ∧
    m₁₂ ≤ ∑ i, a i ^ 12 ∧ d ≤ higher ((π*z)^2) m₆ m₈ m₁₀ m₁₂

lemma product_origin (ha : Path.Normalized a h b) {z d : ℝ} (hz : 0 < z)
    (hu : z ≤ 1/(2*h)) (hd : HigherFit a z d) :
    0 ≤ product a z ∧ product a z ≤ normal z * exp (-(((π*z)^2)^2/12*b^2+d)) := by
  have hp := ha.positive.trans_le ha.bounds.2
  have hc (i) : 0 ≤ π*z*a i ∧ π*z*a i ≤ π/2 := by
    have hn := ha.nonneg i
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left (ha.top i) (by positivity : 0 ≤ π*z)).trans ?_⟩
    have := (le_div_iff₀ (by positivity : 0 < 2*h)).mp hu
    nlinarith [mul_le_mul_of_nonneg_left this pi_pos.le]
  obtain ⟨m₆,m₈,m₁₀,m₁₂,h₆,h₈,h₁₀,h₁₂,he⟩ := hd.bound
  refine ⟨prod_nonneg (fun i _ => cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [(hc i).1,pi_pos]) (hc i).2),
    (central_twelfth ha.unit ha.moment h₆ h₈ h₁₀ h₁₂ hc).trans ?_⟩
  rw [normal,← exp_add,exp_le_exp]
  linarith only [he]

lemma origin_split {z T : ℝ} (ht : 0 < T) (hb : 0 < b) (hz : 0 < z) (hu : z ≤ 1/(2*h)) :
    originAt a T b (1/(2*h)) z =
      2*normal z/((π*z)^2) * ((1-product a z/normal z)/b^2) -
        correction (b*z/T)/T^2*product a z := by
  have hn : 0 < normal z := exp_pos _
  rw [originAt,ite_eq_left hu,correction,kernel,reference,reference]
  field_simp
  ring

/-- Products p and q bound the exponential factors at B and b₀. -/
theorem origin_rectangle (ha : Path.Normalized a h b) {z T b₀ B y d p q C g G : ℝ}
    (ht : 0 < T) (hz : 0 < z) (hl : 0 ≤ b₀) (hb : b₀ ≤ b) (hB : b ≤ B)
    (hy : (π*z)^2 ≤ y) (hg' : g ≤ normal z) (hG : normal z ≤ G)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hin : z ≤ 1/(2*h) → HigherFit a z d ∧
      exp (-(((π*z)^2)^2/12*B^2+d)) ≤ p ∧ exp (-(((π*z)^2)^2/12*b₀^2+d)) ≤ q ∧
      correction (b*z/T)/T^2 ≤ C) :
    2*g*max (1-p) 0/(y*B^2) - C*G*q ≤ originAt a T b (1/(2*h)) z := by
  have hn : 0 < normal z := exp_pos _
  have hb' := ha.positive
  have hB' := hb'.trans_le hB
  have hy' : 0 < (π*z)^2 := by positivity
  have hG' := hn.trans_le hG
  have hg₁ : 2*g/y ≤ 2*normal z/(π*z)^2 :=
    div_le_div₀ (by positivity) (by gcongr) hy' hy
  rw [show 2*g*max (1-p) 0/(y*B^2) = 2*g/y*(max (1-p) 0/B^2) by ring]
  by_cases hu : z ≤ 1/(2*h)
  · obtain ⟨hd,hu₁,hl₁,hc⟩ := hin hu
    obtain ⟨hP,hP'⟩ := product_origin ha hz hu hd
    rw [origin_split ht hb' hz hu]
    apply sub_le_sub
    · apply mul_le_mul hg₁ _ (by positivity) (by positivity)
      refine le_trans ?_ ((gain_secant (c := ((π*z)^2)^2/12) (sq_pos_of_pos hb')
        (pow_le_pow_left₀ hb'.le hB 2) hd.nonneg).trans ?_)
      · apply div_le_div_of_nonneg_right _ (by positivity)
        apply max_le (by linarith only [hu₁])
        exact sub_nonneg.mpr (exp_le_one_iff.mpr
          (neg_nonpos.mpr (add_nonneg (by positivity) hd.nonneg)))
      · apply div_le_div_of_nonneg_right _ (by positivity)
        rw [sub_le_sub_iff_left,div_le_iff₀ hn,mul_comm]
        exact hP'
    · rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_right hc hP).trans (mul_le_mul_of_nonneg_left
        (hP'.trans (mul_le_mul hG ?_ (exp_pos _).le hG'.le)) hC)
      exact le_trans (exp_le_exp.mpr (by gcongr)) hl₁
  · rw [originAt,ite_eq_right hu,mul_zero,sub_zero,reference]
    refine (sub_le_self _ (by positivity)).trans ((mul_le_mul hg₁
      (show max (1-p) 0/B^2 ≤ 1/b^2 from
        div_le_div₀ zero_le_one (max_le (by linarith) zero_le_one) (by positivity)
          (pow_le_pow_left₀ hb'.le hB 2)) (by positivity) (by positivity)).trans_eq ?_)
    field_simp

end
end Halfspace.Two.Sel.Middle
