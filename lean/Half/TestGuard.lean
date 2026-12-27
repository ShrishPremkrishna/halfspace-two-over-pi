import Half.TestProfile

/-! # Scalar part of the direct certificate

One integer scale for the radius, tangent point, required slope and
drift charge. No square root or rational normalization is evaluated in
the replay. The witnesses may round strictly outward. -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups}

structure Plan where
  scale : ℤ
  rad : ℤ
  height : ℤ
  slope : ℤ
  drift : ℤ

def rhs (g : Groups) (p : Plan) :=
  first g * p.scale^2 + p.rad * count g * p.slope

def guard (g : Groups) (p : Plan) : Bool :=
  decide (total g = 2 * center g ∧ 0 < energy g ∧ 0 < count g ∧
    0 < p.scale ∧ 0 ≤ p.rad ∧ 0 < p.height ∧ 0 < p.drift ∧
    0 < rhs g p ∧
    2 * 100000000000000 * (energy g * p.scale^2 + p.rad^2) *
      (2 ^ size g * p.scale)^2 < 314159265358979 * rhs g p ^ 2 ∧
    errSq g * p.scale^2 ≤ (p.drift * energy g * count g)^2)

noncomputable section
def Plan.r (p : Plan) := (p.rad : ℝ) / p.scale
def Plan.h (p : Plan) := (p.height : ℝ) / p.scale
def Plan.y (p : Plan) := (p.slope : ℝ) / p.scale
def Plan.u (p : Plan) := (p.drift : ℝ) / p.scale

private lemma threshold {d m z b t r y : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hr : 0 < m*t^2+r*z*y)
    (hc : 2 * 100000000000000 * (d*t^2+r^2) * (b*t)^2 <
      314159265358979 * (m*t^2+r*z*y)^2) :
    √((d + (r/t)^2)*(2/π)) < m/b + r/t*(z/b*(y/t)) := by
  have hs : m/b + r/t*(z/b*(y/t)) = (m*t^2+r*z*y) / (b*t^2) := by
    field_simp
  rw [hs]
  apply (Real.sqrt_lt' (by positivity)).mpr
  have hπ : 314159265358979 ≤ 100000000000000 * π := by linarith [pi_gt_d20]
  have hh := hc.trans_le (mul_le_mul_of_nonneg_right hπ (sq_nonneg _))
  field_simp
  linarith only [hh]

structure Valid (w : Fin n → ℕ) (g : Groups) (p : Plan) : Prop where
  even : total g = 2 * center g
  count_pos : 0 < count g
  scale_pos : 0 < p.scale
  mass_pos : 0 < mass (block w)
  prob_pos : 0 < prob (block w)
  rad : 0 ≤ p.r
  height : 0 < p.h
  drift : 0 < p.u
  slope : √((mass (block w) + p.r^2)*(2/π)) <
    F (vec (block w)) + p.r*(prob (block w)*p.y)
  err : ∃ c, dot (residual (block w) 0 c) (residual (block w) 0 c) ≤ p.u^2

theorem valid {p : Plan} (hw : Matches w g) (hc : guard g p = true) : Valid w g p := by
  obtain ⟨he,hd,hz,ht,hr,hh,hu,hv,hs,hc⟩ := of_decide_eq_true hc
  refine ⟨he,hz,ht,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hw.energy_eq]; positivity
  · rw [hw.prob_eq he]; positivity
  · unfold Plan.r; positivity
  · unfold Plan.h; positivity
  · unfold Plan.u; positivity
  · rw [hw.energy_eq, hw.first_eq he, hw.prob_eq he]
    unfold rhs at hv hs
    exact threshold (by positivity) (by positivity) (by exact_mod_cast hv) (by exact_mod_cast hs)
  · refine ⟨(first g : ℝ) / (energy g * (count g : ℝ)), ?_⟩
    rw [hw.err_eq he hd hz, Plan.u, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_pow, ← mul_assoc]
    exact_mod_cast hc

end
end Halfspace.Two.Test
