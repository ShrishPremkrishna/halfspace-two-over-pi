import Half.TestCancel

/-! # Removing a direction that vanishes on every tie

Use a test vector with no component in the discarded direction. A
single bound on its off-tie ratio pays for every possible switch.
The perturbation itself need not have unit length. -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {w e u : Fin n → ℝ} {a b t q : ℝ}

private lemma circle_cost (ht : 0 < t) (_hq : 0 ≤ q)
    (hc : 0.70^2 * (1 + (q*t)^2) ≤ t^2) (hb : a^2 + b^2 ≤ 0.70^2) :
    q*t*|a| + b ≤ t := by
  apply le_of_sq_le_sq _ ht.le
  have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1+(q*t)^2 by positivity)
  nlinarith only [sq_nonneg (q*t*b-|a|),h,hc,
    show |a|^2 = a^2 from sq_abs a,congrArg (fun y => (q*t)^2*y) (sq_abs a)]

private lemma remove_dir (he : dot e e = 1) (hp : dot (vec k) e = 0)
    (hz : ∀ x, lin (vec k) x = 0 → lin e x = 0)
    (hx : ∃ x, lin (vec k) x = 0) (ho : dot (vec k) w = 0)
    (hw : dot w w ≤ 0.70^2) (hf : Strict (vec k + w)) :
    ∃ a b : ℝ, ∃ u : Fin n → ℝ, 0 < b ∧ a^2+b^2 ≤ 0.70^2 ∧
      w = a • e + b • u ∧ dot (vec k) u = 0 ∧ dot u u = 1 ∧ dot e u = 0 := by
  let a := dot w e
  let s := w - a • e
  have hs : s ≠ 0 := by
    intro hh
    have h : w = a • e := sub_eq_zero.mp hh
    obtain ⟨x,hx⟩ := hx
    apply hf x
    rw [lin_add,h,lin_smul,hz x hx,hx,mul_zero,add_zero]
  have hd := hat_pos hs
  refine ⟨a,√(dot s s),hat s,hd,?_,?_,?_,hat_self hs,?_⟩
  · rw [sq_sqrt (dot_self_nonneg _)]
    unfold s a
    rw [dot_sub_self,dot_smul_right,dot_smul_left,dot_smul_right,he]
    linarith only [hw]
  · rw [hat,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    exact (add_sub_cancel _ _).symm
  · rw [hat,dot_smul_right]
    unfold s
    rw [dot_sub_right (vec k),dot_smul_right (vec k),ho,hp,mul_zero,sub_zero,mul_zero]
  · rw [hat,dot_smul_right]
    unfold s a
    rw [dot_sub_right e,dot_smul_right e,he,dot_comm e w,mul_one,sub_self,mul_zero]

private lemma remove_bound (ht : 0 < t) (hq : 0 ≤ q) (hb : 0 < b)
    (hl : q*t*|a| + b ≤ t)
    (hz : ∀ x, lin (vec k) x = 0 → lin e x = 0)
    (hs : ∀ x, lin (vec k) x ≠ 0 → |lin e x| ≤ q * |lin (vec k) x|)
    (hw : w = a • e + b • u) (ho : dot (vec k) u = 0) (hu : dot u u = 1)
    (hf : Strict (vec k + w)) :
    F (vec k) + t * (drift k u + ties k (fun x => |lin u x|)) ≤
      √((mass k + t^2) * W (vec k + w)) := by
  have hbt : b ≤ t := by linarith only [hl,show 0 ≤ q*t*|a| from by positivity]
  have hg := G.test_le (vec k+w) (vec k+t • u)
  rw [dot_add_self,dot_smul_right,dot_smul_left,dot_smul_right,ho,hu,
    show dot (vec k) (vec k) + 2 * (t * 0) + t * (t * 1) = mass k + t^2 by
      unfold mass; ring] at hg
  refine le_trans ?_ hg
  rw [F,drift,ties,← Ex_add,← Ex_mul_left,← Ex_add]
  apply Ex_mono
  intro x
  rw [lin_add,lin_add,lin_smul]
  split_ifs with hx
  · rw [hw,lin_add,lin_smul,lin_smul,hz x hx,hx]
    simp only [Real.sign_zero,zero_mul,mul_zero,zero_add,abs_zero,sign_smul hb]
    rw [mul_left_comm,sign_mul_self']
  have hdiff : b * lin (t • u) x - t * lin w x = -(t*a*lin e x) := by
    rw [hw,lin_add,lin_smul,lin_smul,lin_smul]; ring
  have hlim : (1:ℝ)*|b * lin (t • u) x - t * lin w x| ≤ (t-b)*|lin (vec k) x| := by
    rw [hdiff,one_mul,abs_neg,abs_mul,abs_mul,abs_of_pos ht]
    linarith only [mul_le_mul_of_nonneg_left (hs x hx) (show 0 ≤ t*|a| by positivity),
      mul_le_mul_of_nonneg_right hl (abs_nonneg (lin (vec k) x))]
  have hv := hf x
  rw [lin_add] at hv
  have hh := switch_point hx one_pos le_rfl le_rfl hb hbt hlim
    (show lin (vec k) x + 1 * lin w x ≠ 0 by simpa using hv)
  rw [one_mul,one_mul,lin_smul,mul_add (Real.sign (lin (vec k) x)),sign_mul_self'] at hh
  rw [add_zero,mul_left_comm t]
  exact hh

theorem stable_off_direction {Y : ℝ} (hd : 0 < mass k)
    (he : dot e e = 1) (hp : dot (vec k) e = 0)
    (hz : ∀ x, lin (vec k) x = 0 → lin e x = 0)
    (hx : ∃ x, lin (vec k) x = 0)
    (ht : 0 < t) (hq : 0 ≤ q) (hc : 0.70^2 * (1 + (q*t)^2) ≤ t^2)
    (hs : ∀ x, lin (vec k) x ≠ 0 → |lin e x| ≤ q * |lin (vec k) x|)
    (hcmp : √((mass k+t^2)*(2/π)) < F (vec k) + t*Y)
    (hy : ∀ u, dot (vec k) u = 0 → dot u u = 1 → dot e u = 0 →
      Y ≤ drift k u + ties k (fun x => |lin u x|)) : Stable k 0.70 := by
  intro w ho hw hf
  obtain ⟨a,b,u,hb,hh,hw',ho',hu,hperp⟩ := remove_dir he hp hz hx ho hw hf
  have htest := remove_bound ht hq hb (circle_cost ht hq hc hh) hz hs hw' ho' hu hf
  by_contra! hbad
  exact hcmp.not_ge ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy u ho' hu hperp) ht.le)).trans
    (htest.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ mass k + t^2 by positivity)))))

end
end Halfspace.Two.Test
