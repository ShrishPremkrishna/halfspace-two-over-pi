import Half.TestSparseOuter4
import Half.TestSparseTable4

/-! # A unit shift and the larger central cutoffs at four odds -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {k : Fin n → ℤ} {R r W s p e c J A B L : ℝ}

lemma HighData.inside_one (h : HighData k R) : InsideShift k 1 0.6095 := by
  intro v ho hv
  rw [← show micro fourShift.z = 1 by norm_num [micro,fourShift],
    ← show micro fourShift.J = 0.6095 by norm_num [micro,fourShift]]
  apply h.inner_shift fourShift_entry rfl _ _ _ _ _ ho hv
  all_goals norm_num [micro,fourShift]
  all_goals linarith only [h.hi]

lemma SparseData.compare_four (h : SparseData k R 600 4) (hr : R ≤ r)
    (hs : 0 ≤ s) (hl : 4 ≤ s*600) (hu : W ≤ s^2*600-4*s) (hw : (r-4)*600+3*4 ≤ W*600)
    (hv : s*W*600^2+9*4 ≤ (3*p)^2*600^2) (hp : 0 ≤ p)
    (hc : 0 < c) (hc' : c^2+s ≤ 1) (he : 0 ≤ e) (hx : 0.4^2*s^3*r ≤ (e*c^5)^2)
    (hj : 0 ≤ J) (ha : 0 ≤ A) (hb : 0 ≤ B) (hL : 0 ≤ L)
    (ht : Physical k L) (hz : EndPrice k 1 J A B)
    (hm : 0.496+0.70/0.725*(0.6095+(L+0.8*J))+
      0.70*(p+e+0.0045+(0.26*L+0.8*B)) <
      0.0825*(R-1)+0.70/0.725*(1-R/1200-0.000003)-0.00018-(0.054*L+0.8*A)) :
    Stable k 0.70 := by
  refine h.sparse_test (by norm_num) (by norm_num) (by norm_num) hj ha hb hL
    (by positivity) h.inside_one ht hz (h.large_mean h.cutoff (by norm_num) (by norm_num))
    (fun _ => h.central_cost hr hs hl hu hw hv hp hc hc' he hx) ?_
  rwa [mul_one]

end Halfspace.Two.Test
