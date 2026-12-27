import Half.TestSparseJoin
import Half.TestSparseTwos

/-! # Combining the sparse endpoint and the central comparison -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R D Q r W s p e c I J A B L F G z : ℝ}

lemma HighData.sparse_test (h : HighData k R)
    (hz : 0.5 ≤ z) (hz' : z ≤ 1.1) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L) (hf : 0 ≤ F)
    (hs : InsideShift k z I) (hp : Physical k L) (he : EndPrice k z J A B)
    (hg : G*area ≤ √(mass k)*(∫ t in (0:ℝ)..0.4, combined k (0.70/(0.725*z)) t))
    (hd : ∀ v, dot (vec k) v = 0 → dot v v = 1 →
      √(mass k)*|∫ t in (0:ℝ)..0.4, driftIntegrand k v t| ≤ F*area)
    (hm : 0.496+0.70/(0.725*z)*(I+(L+0.8*J))+0.70*(F+(0.26*L+0.8*B)) <
      G-(0.054*L+0.8*A)) : Stable k 0.70 := by
  have hz₀ : 0 < z := by linarith
  have hc : 0 ≤ 0.70/(0.725*z) := by positivity
  have ht : 0.70/(0.725*z) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine uniform_test (by linarith only [h.large]) h.even hz₀
    (show 0 ≤ I+(L+0.8*J) by positivity) (show 0 ≤ F+(0.26*L+0.8*B) by positivity)
    (fun _ => h.sparse_shift hz₀.le hz' hj hs hp he) ?_
    (hm.trans_le (h.sparse_mean hp hc ht ha (he.mean _ hc ht) hg))
  intro v ho hv
  exact h.sparse_drift hp hv hb (he.drift _ hv) (hd _ ho hv)

lemma SparseData.compare (h : SparseData k R D Q) (hr : R ≤ r)
    (hs : 0 ≤ s) (hl : 4 ≤ s*D) (hu : W ≤ s^2*D-4*s) (hw : (r-4)*D+3*Q ≤ W*D)
    (hv : s*W*D^2+9*Q ≤ (3*p)^2*D^2) (hp : 0 ≤ p)
    (hc : 0 < c) (hc' : c^2+s ≤ 1) (he : 0 ≤ e) (hx : 0.4^2*s^3*r ≤ (e*c^5)^2)
    (hj : 0 ≤ J) (ha : 0 ≤ A) (hb : 0 ≤ B) (hL : 0 ≤ L)
    (ht : Physical k L) (hz : EndPrice k 1.1 J A B)
    (hm : 0.496+0.70/(0.725*1.1)*(0.5535+(L+0.8*J))+
      0.70*(p+e+0.0045+(0.26*L+0.8*B)) <
      0.0816*(R-1)+0.70/(0.725*1.1)*0.9869-0.0034-(0.054*L+0.8*A)) :
    Stable k 0.70 := by
  exact h.sparse_test (by norm_num) le_rfl (by norm_num) hj ha hb hL
    (by positivity) h.inside11 ht hz (h.central_mean (by norm_num) (by norm_num))
    (fun _ => h.central_cost hr hs hl hu hw hv hp hc hc' he hx) hm

lemma SparseData.lower {l : ℝ} (h : SparseData k R D Q) (hl : l ≤ 4)
    (hd : 3*Q ≤ (4-l)*D) : l ≤ R := by
  apply le_of_mul_le_mul_right _ h.pos
  linarith only [h.fourth,ratio_sparse k,h.few,hd,
    mul_le_mul_of_nonneg_left h.cutoff (sub_nonneg.mpr hl)]

lemma SparseData.budget {l P : ℝ} {j : ℕ} {m : SparseSpec}
    (h : SparseData k R D Q) (hj : j ≤ odds k) (hr : R ≤ r)
    (hm : m.j = j) (hp : OddPrice l P) (ht : j = odds k ∨ 1 ≤ 21*l)
    (hw : (r-4)*D+3*Q ≤ W*D)
    (ha : l*W*D+j*P ≤ (micro m.a)^2*D) (hc : (micro m.a)^2+(micro m.c)^2 ≤ 1) :
    Nonempty (m.Selection k) := by
  subst j
  exact h.pick hj hp ht (by linarith only [hw,
    mul_le_mul_of_nonneg_right hr (by linarith only [h.minD] : 0 ≤ D)]) ha hc

end
end Halfspace.Two.Test
