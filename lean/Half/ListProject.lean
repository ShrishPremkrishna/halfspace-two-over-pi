import Half.ListMerge

/-! # Integer drift projected off both the block and the pair -/
namespace Halfspace.Two.Test
open Real Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {b u : Fin n → ℝ}
  {I J : ℕ} {s T A B V : ℤ}

def pairErrSq (g : Groups) (I J : ℕ) (s T A B : ℤ) : ℤ :=
  let r := fun i : ℕ => T * corr g i - A * i
  groupSum g (fun i => (r i)^2) - 2 * B * (r I + s * r J) + B^2 * 2

lemma pair_eval (a : PairData b) (ha : a.s = 1) (hs : a.t = s)
    (v : Fin n → ℝ) : dot v b = v a.i + s * v a.j := by
  conv_lhs => rw [a.eq]
  simp [dot,mul_add,sum_add_distrib,ha,hs,mul_comm]

lemma projected_drift (hw : Matches w g) (he : total g = 2 * center g)
    (a : PairData b) (hb : IsPair b) (hi : w a.i = I) (hj : w a.j = J)
    (ha : a.s = 1) (hs : a.t = s)
    (ht : 0 < T) (hv : 0 ≤ V) (herr : pairErrSq g I J s T A B ≤ V^2)
    (ho : dot (vec (block w)) u = 0) (hu : dot u u = 1) (hp : dot b u = 0) :
    -((V : ℝ)/(T * 2^size g)) ≤ drift (block w) u := by
  let f := fun i : ℕ => T * corr g i - A * i
  let v := fun i => (f (w i) : ℝ)
  have heq : v = ((T : ℝ) * 2^size g) • strictVec (block w) - (A:ℝ) • vec (block w) := by
    funext i
    simp only [v,f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hw.strict_eq he,vec,block]
    push_cast
    field_simp
  have hvv : dot v v = (groupSum g (fun i => (f i)^2) : ℤ) := by
    rw [dot_self_eq,← hw.sum_all _ (by simp [f])]
    simp [v]
  have hbnd : dot (v - (B:ℝ) • b) (v - (B:ℝ) • b) ≤ (V:ℝ)^2 := by
    rw [dot_sub_self,dot_smul_right,dot_smul_left,dot_smul_right,hb.dot_self,
      hvv,pair_eval a ha hs]
    change (groupSum g (fun i => (f i)^2) : ℤ) - 2 * ((B:ℝ) *
      ((f (w a.i):ℝ) + s * (f (w a.j):ℝ))) + B * (B * 2) ≤ (V:ℝ)^2
    rw [hi,hj]
    have hh : (pairErrSq g I J s T A B : ℝ) ≤ (V:ℝ)^2 := by exact_mod_cast herr
    unfold pairErrSq at hh
    dsimp only at hh
    push_cast at hh
    unfold f
    push_cast
    linarith only [hh]
  have h := dot_cs (v - (B:ℝ) • b) u
  rw [hu,mul_one] at h
  have h1 := h.trans hbnd
  rw [dot_sub_left,dot_smul_left,hp,mul_zero,sub_zero,heq,dot_sub_left,
    dot_smul_left,dot_smul_left,ho,mul_zero,sub_zero,dot_comm (strictVec _)] at h1
  unfold strictVec at h1
  rw [← Ex_mul_lin] at h1
  apply neg_le.mp
  rw [le_div_iff₀ (by positivity : 0 < (T:ℝ) * 2^size g), neg_mul,mul_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [neg_sq]
  exact h1

end Halfspace.Two.Test
