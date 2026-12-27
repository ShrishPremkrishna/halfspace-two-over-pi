import Half.ListProject

/-! # Checking a pair certificate by integer arithmetic -/
namespace Halfspace.Two.Test
open Real Finset

structure PairCert where
  I : ℕ
  J : ℕ
  s : ℤ
  Z : ℕ
  merged : Groups
  T : ℤ
  A : ℤ
  B : ℤ
  V : ℤ
  Q : ℤ
  t : ℤ
  h : ℤ
  Y : ℤ
  weights : Overrides

def PairCert.plan (c : PairCert) : Plan := ⟨c.T,0,c.h,c.Y,0⟩

def listPairCheck (g : Groups) (c : PairCert) : Bool :=
  let l := ((expand g).erase c.I).erase c.J
  let m := c.merged
  let d := energy g
  let x := (c.I : ℤ) + c.s * c.J
  let R := first g*c.T^2 + c.t*((count g : ℤ)*c.Y-c.V)
  decide ((expand g).Perm (c.I::c.J::l) ∧
    (expand m).Perm (if c.Z = 0 then l else c.Z::l) ∧
    (c.s = 1 ∨ c.s = -1) ∧ (c.Z:ℤ) = c.I - c.J*c.s ∧
    total g = 2*center g ∧ 0 < d ∧ 0 < energy m ∧
    count m * 2^size g = 2 * count g * 2^size m ∧
    0 < c.T ∧ 0 < c.t ∧ 0 ≤ c.V ∧ 0 ≤ c.Q ∧
    pairErrSq g c.I c.J c.s c.T c.A c.B ≤ c.V^2 ∧
    (c.T*(d+|x|))^2 ≤ c.Q^2*d*(2*d-x^2) ∧
    49*(c.T^4 + (c.Q*c.t)^2) ≤ 100*(c.t*c.T)^2 ∧ 0 < R ∧
    2 * 10^14 * (d*c.T^2+c.t^2) * (2^size g * c.T)^2 < 314159265358979 * R^2) &&
  momentCheck m c.plan (pilot m c.plan) (prices c.weights)

private lemma pair_length_cmp {d x L Q T : ℝ} (hd : 0 < d)
    (hL : 0 ≤ L) (he : L^2 = 2-x^2/d) (hT : 0 < T) (hQ : 0 ≤ Q)
    (hc : (T*(d+|x|))^2 ≤ Q^2*d*(2*d-x^2)) :
    0 < L ∧ 1 + |x|/d ≤ Q/T*L := by
  have h : 1 + |x|/d ≤ Q/T*L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he]
    field_simp
    linarith only [hc]
  refine ⟨?_,h⟩
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by positivity)

private lemma pair_circle_cmp {T t Q : ℝ} (hT : 0 < T)
    (hc : 49*(T^4+(Q*t)^2) ≤ 100*(t*T)^2) :
    0.70^2 * (1+(Q/T*(t/T))^2) ≤ (t/T)^2 := by
  field_simp
  linarith only [hc]

private lemma pair_cmp {T t m p y v d b : ℝ} (ht : 0 < T) (hb : 0 < b)
    (hr : 0 < m*T^2+t*(p*y-v))
    (hc : 2*10^14*(d*T^2+t^2)*(b*T)^2 < 314159265358979 * (m*T^2+t*(p*y-v))^2) :
    √((d+(t/T)^2)*(2/π)) < m/b + t/T*(p/b*(y/T)-v/(T*b)) := by
  have h : m/b + t/T*(p/b*(y/T)-v/(T*b)) = (m*T^2+t*(p*y-v))/(b*T^2) := by
    field_simp
  rw [h]
  apply (Real.sqrt_lt' (by positivity)).mpr
  have hπ : 314159265358979 ≤ 10^14 * π := by linarith [pi_gt_d20]
  have hh := hc.trans_le (mul_le_mul_of_nonneg_right hπ (sq_nonneg _))
  field_simp
  linarith only [hh]

set_option maxHeartbeats 800000 in
theorem checked_pair {n : ℕ} {k : Fin n → ℤ} {g : Groups} {c : PairCert}
    (hw : Matches (fun i => (k i).natAbs) g) (hc : listPairCheck g c = true) :
    Stable k 0.70 := by
  apply reflect_stable
  let w := fun i => (k i).natAbs
  obtain ⟨hg,hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hsrc,hdst,hs,hz,he,hd,hd',hp,hT,ht,hV,hQ,herr,hL,hc,hr,hsq⟩ := of_decide_eq_true hg
  obtain ⟨b,a,u,hb,hi,hj,ha,hs',hmerge,hu⟩ := matching_merge hw hsrc hdst hs hz
  have hv := valid hu (Bool.and_eq_true_iff.mp hm).1
  have hdw : 0 < mass (block w) := by rw [hw.energy_eq]; exact_mod_cast hd
  have hT' : 0 < (c.T:ℝ) := by exact_mod_cast hT
  have ht' : 0 < (c.t:ℝ) := by exact_mod_cast ht
  have hQ' : 0 ≤ (c.Q:ℝ) := by exact_mod_cast hQ
  have hdub : dot (vec (block w)) b = (c.I:ℝ) + c.s*c.J := by
    rw [pair_eval a ha hs']
    simp [vec,block,w,hi,hj]
  have hl := pair_length_cmp hdw (show 0 ≤ length (block w) b from sqrt_nonneg _)
    (pair_length hdw hb) hT' hQ' (by rw [hdub,hw.energy_eq]; exact_mod_cast hL)
  refine stable_pair (k := block w) (D := (c.V:ℝ)/(c.T*2^size g)) (y := (c.Y:ℝ)/c.T)
    (t := (c.t:ℝ)/c.T) (q := (c.Q:ℝ)/c.T) a hb hdw ?_ ?_ ?_ hl.1
    (block_gap (hw.total.trans he)) (by positivity) (by positivity)
    (pair_circle_cmp hT' (by exact_mod_cast hc)) hl.2 ?_ ?_ ?_
  · rw [hmerge,hu.energy_eq]; exact_mod_cast hd'
  · rw [hmerge,hu.prob_eq hv.even,hw.prob_eq he,← mul_div_assoc,
      div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast hp
  · rw [hmerge]; exact hv.prob_pos
  · rw [hw.energy_eq,hw.first_eq he,hw.prob_eq he]
    exact pair_cmp hT' (by positivity) (by exact_mod_cast hr) (by exact_mod_cast hsq)
  · intro v ho hv' hbu
    exact projected_drift hw he a hb hi hj ha hs' hT hV herr ho hv' hbu
  · rw [hmerge]
    intro v ho hv'
    have h := checked_moment hu hm ho hv'
    simpa [Plan.y,Plan.u,PairCert.plan] using h.le

end Halfspace.Two.Test
