import Half.ListSharp

/-! # Integer bounds on the two tilted cross terms -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {b u : Fin n → ℝ}

structure CrossPlan where
  A : ℤ
  B : ℤ
  P : ℤ
  U : ℤ

def crossCheck (g : Groups) (x y : ℕ) (s T : ℤ) (c : CrossPlan) : Bool :=
  let d := energy g
  let m := pairMass g x y s
  let h := ((x:ℤ)+s*y)^2
  decide (0 ≤ c.U ∧ 0 ≤ c.P ∧ 0 ≤ m ∧
    2*10^14 * (c.P*2^size g)^2 * (2*d-h) ≤ 314159265358979 * (d*m*T)^2 ∧
    314159265359*d*crossCost g x y s T c.A c.B ≤ 2*10^11*(2*c.U*2^size g)^2)

private lemma product_lower {d m L T B P H Y : ℝ} (hd : 0 < d) (hL : L^2 = 2-H/d)
    (ht : 0 < T) (hb : 0 < B) (hm : 0 ≤ m) (he : B*Y = 2*m)
    (hc : 2*10^14*(P*B)^2*(2*d-H) ≤ 314159265358979*(d*m*T)^2) :
    P/T * L ≤ √(π*d/2) * Y / 2 := by
  rw [(eq_div_iff_mul_eq hb.ne').mpr (by linarith only [he] : Y*B = 2*m)]
  have hπ : 314159265358979 ≤ 10^14 * π := by linarith [pi_gt_d20]
  have h := hc.trans (mul_le_mul_of_nonneg_right hπ (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hL,div_pow _ 2,mul_pow _ (2*m/B),sq_sqrt (by positivity)]
  field_simp
  linarith only [h]

private lemma product_upper {d e T U B Y : ℝ} (hd : 0 < d) (ht : 0 < T)
    (hb : 0 < B) (hu : 0 ≤ U) (he : (T*B*Y)^2 ≤ e)
    (hc : 314159265359*d*e ≤ 2*10^11*(2*U*B)^2) :
    -(U/T) ≤ √(π*d/2) * Y / 2 := by
  have hπ : 10^11 * π ≤ (314159265359:ℝ) := by linarith [pi_lt_d20]
  have hh := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ hd.le)
    (sq_nonneg (T*B*Y))).trans (mul_le_mul_of_nonneg_left he (by positivity))).trans hc
  apply neg_le.mp
  apply le_of_sq_le_sq _ (by positivity)
  rw [neg_sq,div_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < B^2 by positivity)
  linarith only [hh]

lemma PairData.dot_sq_sign (a : PairData b) (w : Fin n → ℕ) :
    dot (vec (block w)) b ^ 2 = ((w a.i:ℝ)+a.sgnPair*w a.j)^2 := by
  conv_lhs => lhs; rhs; rw [a.eq]
  simp only [dot,vec,block,mul_add,Finset.sum_add_distrib]
  rcases a.left with h|h <;> simp [h,sgnPair] <;> ring

theorem cross_valid {p : LightPlan} {c : CrossPlan} (hw : Matches w g)
    (hl : lightGuard g p = true) (a : PairData b) (hb : IsPair b)
    (hc : crossCheck g (w a.i) (w a.j) a.sgnPair p.t c = true)
    (ho : dot (vec (block w)) u = 0) (hu : dot u u = 1) (hbu : dot b u = 0) :
    c.P/(p.t:ℝ) * length (block w) b ≤ pairProduct (block w) b b ∧
      -(c.U/(p.t:ℝ)) ≤ pairProduct (block w) b u := by
  obtain ⟨he,hd,hz,ht,_⟩ := of_decide_eq_true hl
  obtain ⟨hU,_,hm,h₁,h₂⟩ := of_decide_eq_true hc
  have hp := light_valid hw hl
  have hn := pair_length hp.pos hb
  rw [a.dot_sq_sign,hw.energy_eq] at hn
  unfold pairProduct tied normFactor
  rw [hw.energy_eq]
  have hd' : 0 < (energy g:ℝ) := by exact_mod_cast hd
  exact ⟨product_lower hd' hn (by positivity) (by positivity) (by exact_mod_cast hm)
    (a.pair_cross hw he hz hp.nonzero) (by exact_mod_cast h₁),
    product_upper hd' (by positivity) (by positivity) (by positivity)
      (a.cross_sq hw he hz hp.nonzero ho hbu hu p.t c.A c.B) (by exact_mod_cast h₂)⟩

end Halfspace.Two.Test
