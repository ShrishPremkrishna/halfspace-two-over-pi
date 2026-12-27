import Half.SelFourthCode

/-! # Real quantities behind one call to centerEntry -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}
  {H β : ℝ} {l r d low high j : ℕ}

lemma bounds_of_valid {D : BoxData} (hd : validBox D = true) (hi : InBox D H β) :
    Bounds (params D) H β := by
  simp only [validBox,Bool.and_eq_true,decide_eq_true_eq] at hd
  have ⟨h₁,h₂,h₃,h₄⟩ := hi
  constructor <;> simp only [params,A,Nat.cast_mul,Nat.cast_ofNat]
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
  · linarith only [h₄]
  all_goals first | omega | split <;> omega

lemma Bounds.beta_hi (hd : Bounds p H β) : β ≤ 0.33 := by
  have h := hd.bhi
  have h' : (p.B:ℝ) ≤ 330000 := by exact_mod_cast hd.bmax
  norm_num [A] at h
  linarith

lemma Bounds.stop (hd : Bounds p H β) :
    2.8+β*1.06 ≤ (((p.last+1)*grid:ℕ):ℝ)/A := by
  have h := hd.bhi
  norm_num [A] at h
  rcases hd.last with ⟨he,hh⟩|he
  · have h' : (p.B:ℝ) ≤ 280000 := by exact_mod_cast hh
    norm_num [he,grid,A]
    linarith
  norm_num [he,grid,A]
  linarith [hd.beta_hi]

lemma projection_bound (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hm : mass k = d) : |score a k| ≤ (projection p d:ℝ)/A := by
  have hb := ha.positive
  have hH := hb.trans_le ha.bounds.2
  have hp := apos
  rw [projection,Nat.cast_min,← min_div_div_right hp.le]
  refine le_min ((score_le hH.le (fun i =>
    (abs_of_nonneg (ha.nonneg i)).trans_le (ha.top i)) k).trans ?_) ?_
  · rw [hm,Nat.cast_mul,mul_div_assoc,mul_comm H]
    exact mul_le_mul_of_nonneg_left hd.hhi (by positivity)
  · apply fourth_mono (by positivity)
    have hh := score_fourth a k
    rw [ha.moment,hm] at hh
    rw [Even.pow_abs (by decide : Even 4)]
    refine hh.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hd.bhi 2)
      (by positivity)).trans ?_)
    have hr := root4_up (p.B^2*AA*d^3)
    rw [div_pow _ _ 4,le_div_iff₀ (by positivity)]
    refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans hr)
    push_cast
    rw [aa_sq]
    field_simp
    exact le_rfl

lemma head_residual (ha : Path.Normalized a H β) (i : Fin n) (hi : a i = H) (k : Fin n → ℤ) :
    (score a k*H-vec k i)^2 ≤ radius a k^2*(1-H^2) := by
  let v := fun t : Fin n => if t = i then (1:ℝ) else 0
  have he (u : Fin n → ℝ) : dot u v = u i := by simp [dot,v]
  have hv : dot v v = 1 := by rw [he]; simp [v]
  have hr : dot (residual a k) a = 0 := by
    rw [residual,dot_sub_left,dot_smul_left,ha.unit,mul_one,dot_comm (vec k) a,score,sub_self]
  have hh := dot_cs (residual a k) (v-H • a)
  rw [dot_sub_right,he,dot_smul_right,hr,mul_zero,sub_zero,residual_sq ha.unit,
    dot_sub_self,hv,dot_smul_right,dot_comm v a,he,hi,dot_smul_left,dot_smul_right,ha.unit] at hh
  simp only [residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hi] at hh
  linarith only [hh]

def RowCut (r : ℕ) := r ≤ 680000 ∨ r = 690000 ∨ 695000 ≤ r

structure RowInput (p : Param) (a : Fin n → ℝ) (H β : ℝ) (k : Fin n → ℤ)
    (l r d low high j : ℕ) : Prop where
  norm : Path.Normalized a H β
  bounds : Bounds p H β
  active : Active a H β k
  mass_eq : mass k = d
  rad_lo : (l:ℝ)/A ≤ radius a k
  rad_hi : radius a k ≤ (r:ℝ)/A
  score_lo : (low:ℝ)/A ≤ score a k
  score_hi : score a k ≤ (high:ℝ)/A
  pos : 0 < low
  max_pos : 1 ≤ j
  j_le : j ≤ 84
  attained : ∃ i, a i = H ∧ vec k i = (j:ℝ)
  bound : ∀ i, (k i).natAbs ≤ j
  cut : RowCut r
  excluded : ¬ Contact upperContacts a

namespace RowInput
variable (u : RowInput p a H β k l r d low high j)
include u

lemma head_errors :
    (p.h:ℝ)*low/A-j*A ≤ |score a k*H-j| * A ∧
      (j:ℝ)*A-p.H*high/A ≤ |score a k*H-j| * A := by
  have hp := apos
  have hh := u.norm.positive.trans_le u.norm.bounds.2
  have hs := u.active.pos
  have h₁ := mul_le_mul u.score_lo u.bounds.hlo (by positivity) hs.le
  have h₂ := mul_le_mul u.score_hi u.bounds.hhi hh.le (by positivity)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
    field_simp at h₁ ⊢
    linarith only [h₁]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (neg_le_abs _) hp.le)
    field_simp at h₂ ⊢
    linarith only [h₂]

lemma head_pass :
    (max (p.h*low/A-j*A) (j*A-ceilQ (p.H*high) A))^2*AA ≤ r^2*(AA-p.h^2) := by
  have hp := apos
  have h₁ := u.head_errors
  have h₂ : ((max (p.h*low/A-j*A) (j*A-ceilQ (p.H*high) A):ℕ):ℝ) ≤ |score a k*H-j| * A := by
    rw [Nat.cast_max]
    apply max_le
    · apply cut_le _ _ (by positivity)
      refine le_trans (sub_le_sub (down_le _ _) le_rfl) ?_
      rw [Nat.cast_mul,Nat.cast_mul]
      exact h₁.1
    · apply cut_le _ _ (by positivity)
      refine le_trans (sub_le_sub le_rfl (le_up _ _)) ?_
      rw [Nat.cast_mul,Nat.cast_mul]
      exact h₁.2
  obtain ⟨i,hi,hj⟩ := u.attained
  have hh := head_residual u.norm i hi k
  rw [hj] at hh
  have h₀ := u.norm.positive.trans_le u.norm.bounds.2
  have hu : H ≤ 1 := by
    have h := u.bounds.hhi
    have h' : (p.H:ℝ) ≤ 550000 := by exact_mod_cast u.bounds.hmax
    norm_num [A] at h
    linarith
  have hm := hh.trans (mul_le_mul (pow_le_pow_left₀ (radius_nonneg a k) u.rad_hi 2)
    (sub_le_sub le_rfl (pow_le_pow_left₀ (by positivity) u.bounds.hlo 2))
    (by nlinarith) (sq_nonneg _))
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow,sq_abs] at h₃
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,cast_cut,Nat.cast_pow,aa_sq]
  refine le_trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
    (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)))
  field_simp at hm
  linarith only [hm]

end RowInput
end
end Halfspace.Two.Sel.Middle
