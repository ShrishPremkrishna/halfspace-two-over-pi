import Half.CountKernel

/-! # The two ends of the telescoping remainder at six lights -/
namespace Halfspace.Two.Count.Kernel
open Y
noncomputable section

lemma central_pos (r : ℕ) : 0 < tie r := by rw [← pn_even]; exact pn_pos _

lemma edge₁ (a : ℕ) : coeff a 1 0 = tie a / (2*a+2) := by
  rw [s,base,base,tie_succ]; field_simp; ring

lemma edge₂ (a : ℕ) : coeff a 2 0 = 3*tie a / ((2*a+2)*(2*a+4)) := by
  rw [s,edge₁,edge₁,tie_succ]; push_cast; field_simp; ring

lemma edge₃ (a : ℕ) : coeff a 3 0 = 15*tie a / ((2*a+2)*(2*a+4)*(2*a+6)) := by
  rw [s,edge₂,edge₂,tie_succ]; push_cast; field_simp; ring

lemma edge₄ (a : ℕ) : coeff a 4 0 = 105*tie a / ((2*a+2)*(2*a+4)*(2*a+6)*(2*a+8)) := by
  rw [s,edge₃,edge₃,tie_succ]; push_cast; field_simp; ring

lemma central_growth {r n : ℕ} (hr : r ≤ n) : (r:ℝ)*tie r^2 ≤ n*tie n^2 := by
  induction n, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    apply ih.trans
    rw [tie_succ,Nat.cast_succ,mul_pow,mul_left_comm]
    rw [mul_comm (tie n ^ 2)]
    have hn : (n:ℝ) ≤ (n+1:ℝ)*((2*n+1)/(2*n+2))^2 := by
      field_simp
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (tie n))]

lemma quarter {r : ℕ} (hr : 1 ≤ r) : 2/5*tie r ≤ tie (4*r+1) := by
  have hg := central_growth (r := r) (n := 4*r+1) (by omega)
  push_cast at hg
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht := central_pos (4*r+1)
  have hs : (2/5*tie r)^2 ≤ tie (4*r+1)^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by linarith)
    nlinarith only [hg,mul_le_mul_of_nonneg_right hr' (sq_nonneg (tie (4*r+1))),
      sq_nonneg (tie (4*r+1))]
  nlinarith only [ht,hs]

lemma exceptional (r : ℕ) :
    coeff 3 4 (2*r+1) = -coeff 3 3 (2*(r+1))/2 := by
  rw [s,c 3 3,diag_odd,show 2*r+1+1=2*(r+1) by omega]
  ring

lemma pay {r : ℕ} (hr : 1 ≤ r) :
    0 ≤ 2*(r:ℝ)*coeff (4*r+1) 4 0 - coeff 3 3 (2*r)/2 := by
  rw [edge₄,diag₃]
  push_cast
  apply sub_nonneg.mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (quarter hr)
      (by norm_num : (0:ℝ) ≤ 105)) (by positivity)) (by positivity : (0:ℝ) ≤ 2*r))
  have ht := central_pos r
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  field_simp
  obtain ⟨n,hn,he⟩ := exists_nonneg_add_of_le hr'
  rw [← he]
  ring_nf
  linarith only [hn,show 0 ≤ n^2 by positivity,show 0 ≤ n^3 by positivity,
    show 0 ≤ n^4 by positivity,show 0 ≤ n^5 by positivity]

end
end Halfspace.Two.Count.Kernel
