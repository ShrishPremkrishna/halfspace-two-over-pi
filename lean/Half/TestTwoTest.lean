import Half.TestTwoSwitch
import Half.TestSparseLarge

/-! # The merged comparison for exactly two odds -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b : Fin n → ℝ} {R r W s p e c A B : ℝ}

structure TwoPrice (k : Fin n → ℤ) (A B : ℝ) : Prop where
  mean : backArea k (fun t => -combined k (0.85/(0.725*1.3)) t) 0 4.5 ≤ A
  drift : ∀ v, dot v v = 1 → backArea k (fun t => -driftIntegrand k v t) 0 4.5 ≤ B

namespace SparseData
variable (h : SparseData k R 800 2)
include h

lemma two_price {m : SparseSpec} {a d : ℤ} (hp : Nonempty (m.Selection k))
    (ha : 0 ≤ micro m.a) (hc : 0 ≤ micro m.c) (hj : m.j ≤ 9)
    (ht : PairPrice m 37000 a d) : TwoPrice k (micro a) (micro d) := by
  obtain ⟨q⟩ := hp
  have hs : 28.28 ≤ √(mass k) := (le_sqrt (by norm_num) h.pos.le).mpr
    (by linarith only [h.cutoff])
  have hr : 1.04 ≤ micro 37000*√(mass k) := by
    unfold micro
    push_cast
    linarith only [hs]
  have hi (v) (hv : dot v v = 1) : PairInput q 37000 (0.85/(0.725*1.3)) v :=
    ⟨h.large,h.even,hv,by norm_num,by norm_num,ha,hc,hj,hr⟩
  exact ⟨(ht (hi _ (unit_self h.pos))).1,fun v hv => (ht (hi v hv)).2⟩

lemma two_compare (a : OddPair k b) (hr : R ≤ r)
    (hs : 0 ≤ s) (hl : 4 ≤ s*800) (hu : W ≤ s^2*800-4*s) (hw : (r-4)*800+3*2 ≤ W*800)
    (hv : s*W*800^2+9*2 ≤ (3*p)^2*800^2) (hp : 0 ≤ p)
    (hc : 0 < c) (hc' : c^2+s ≤ 1) (he : 0 ≤ e) (hx : 0.4^2*s^3*r ≤ (e*c^5)^2)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : TwoPrice k A B)
    (hm : 0.61225+0.85/(0.725*1.3)*(1.06*0.481)+
      0.85*(p+e+0.0045+(0.26*0.027+0.8*B)) <
      0.0825*(R-1)+0.85/(0.725*1.3)*(1-R/1200-0.000003)-0.00018-(0.054*0.027+0.8*A)) :
    Stable k 0.70 := by
  have hq : odds k ≤ 6 := by exact_mod_cast (show (odds k:ℝ) ≤ 6 by linarith only [h.few])
  have ht : Physical k 0.027 := physical_six (by linarith only [h.cutoff]) hq
    (h.fourth.le.trans (mul_le_mul_of_nonneg_right h.hi h.pos.le))
  refine a.switch (B := p+e+0.0045+(0.26*0.027+0.8*B)) h ?_ (hm.trans_le ?_)
  · intro v ho hv'
    exact h.sparse_drift ht hv' hb (hz.drift v hv')
      (h.central_cost hr hs hl hu hw hv hp hc hc' he hx ho hv')
  exact h.sparse_mean ht (by norm_num) (by norm_num) ha hz.mean
    (h.large_mean (by linarith only [h.cutoff]) (by norm_num) (by norm_num))

end SparseData
end
end Halfspace.Two.Test
