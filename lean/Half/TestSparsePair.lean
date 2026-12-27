import Half.TestSparseBands

/-! # The mass and drift rectangles at the endpoint -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {s : SparseSpec}
  {x y f g b A B : ℤ} {u t d : ℝ}

lemma reflected_trig (hu : 0 ≤ u) (ht : u ≤ π/12) :
    1 ≤ 1.08*sin (π/2-u)^2 ∧ |cos (π/2-u)| ≤ 1.04*u*|sin (π/2-u)| := by
  rw [sin_pi_div_two_sub,cos_pi_div_two_sub]
  have hp : 0.965 ≤ cos u := by
    linarith only [one_sub_sq_div_two_le_cos (x := u),
      pow_le_pow_left₀ hu (by linarith only [ht,pi_lt_d6] : u ≤ 0.262) 2]
  constructor
  · linarith only [pow_le_pow_left₀ (by norm_num) hp 2]
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hu (by linarith)),abs_of_nonneg (by linarith : 0 ≤ cos u)]
  linarith only [sin_le hu,mul_le_mul_of_nonneg_left hp hu,hu]

def pairGuard (s : SparseSpec) (x y f g : ℤ) : Bool :=
  decide (0 ≤ x ∧ x ≤ y ∧ y ≤ 4500000) &&
    sineCheck s.j ((s.a*y)^2) f && sineCheck (s.j-1) ((s.a*y)^2) g

def pairMean (s : SparseSpec) (x y f : ℤ) :=
  (y-x)*108*f*upperExp ((lowerArg s.c x 0)^2)

def pairDrift (s : SparseSpec) (b x y f g : ℤ) :=
  let m := lowerArg s.c x 0
  (y-x)*b*y*(300000000*g+256*f*max 1000000 m)*upperExp (m^2)

def meanScale (A : ℤ) := (A:ℝ)/100000000000000000000000000
def driftScale (A : ℤ) := (A:ℝ)/100000000000000000000000000000000000000000000

structure PairInput (p : s.Selection k) (b : ℤ) (d : ℝ) (v : Fin n → ℝ) : Prop where
  large : 308 ≤ mass k
  even : EvenForm k
  unit : dot v v = 1
  lo : 0 ≤ d
  hi : d ≤ 2
  odd : 0 ≤ micro s.a
  rest : 0 ≤ micro s.c
  count : s.j ≤ 9
  radius : 1.04 ≤ micro b * √(mass k)

namespace PairInput
variable {p : s.Selection k} (h : PairInput p b d v)
include h

lemma mean_point (hu : 0 ≤ u) (ht : u ≤ π/12) (hh : √(mass k)*u ≤ micro y)
    (hy : micro x ≤ √(mass k)*u) (hf : sineCheck s.j ((s.a*y)^2) f = true) :
    -combined k d (π/2-u) ≤ 1.08*micro f*pico (upperExp ((lowerArg s.c x 0)^2)) := by
  have hp : 0 < mass k := by linarith only [h.large]
  have hs := sine_valid hf
  have hx : (micro s.a*(√(mass k)*u))^2 ≤ fineUnit ((s.a*y)^2) := by
    rw [show fineUnit ((s.a*y)^2) = (micro s.a*micro y)^2 by
      unfold fineUnit micro; push_cast; ring]
    exact pow_le_pow_left₀ (mul_nonneg h.odd (by positivity))
      (mul_le_mul_of_nonneg_left hh h.odd) 2
  obtain ⟨hl,hm⟩ := arg_floor s.c x 0
  rw [show micro 0 = 0 by norm_num [micro],sub_zero] at hm
  have he := p.product (v := 0) h.rest hu ht (show (0:ℝ) ≤ 0 by norm_num)
    (by simp) hs (by
      simp only [Pi.zero_apply,sub_zero,mul_pow u,← mul_sum]
      rw [mul_pow,mul_pow,sq_sqrt hp.le] at hx
      linarith only [hx,mul_le_mul_of_nonneg_left p.energy (sq_nonneg u)])
  rw [add_zero,sub_zero] at he
  have hb := (bell_anti hl (hm.trans
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left hy h.rest)))).trans (bell_grid _)
  have hz := he.trans (mul_le_mul_of_nonneg_left hb hs.2.1)
  have ha := (reflected_trig hu ht).1
  have hpos : 0 < sin (π/2-u)^2 := by linarith
  have hi := combined_loss k (t := π/2-u) (by linarith only [ht,pi_pos])
    (by linarith only [hu]) h.lo h.hi
  rw [neg_le_iff_add_nonneg] at hi
  have hh' := (div_le_iff₀ hpos).mpr (show |phi ((π/2-u) • vec k)| ≤
      1.08*micro f*pico (upperExp ((lowerArg s.c x 0)^2))*sin (π/2-u)^2 by
    linarith only [hz,mul_le_mul_of_nonneg_right ha (abs_nonneg (phi ((π/2-u) • vec k))),
      mul_le_mul_of_nonneg_right hz hpos.le])
  linarith only [hi,hh']

lemma drift_point (hu : 0 ≤ u) (ht : u ≤ π/12) (hh : √(mass k)*u ≤ micro y)
    (hy : micro x ≤ √(mass k)*u) (hf : sineCheck s.j ((s.a*y)^2) f = true)
    (hg : sineCheck (s.j-1) ((s.a*y)^2) g = true) :
    -driftIntegrand k v (π/2-u) ≤ micro b*micro y*
      (3*micro g+2.56*micro f*max 1 (micro (lowerArg s.c x 0)))*
        pico (upperExp ((lowerArg s.c x 0)^2)) := by
  have hp : 0 < mass k := by linarith only [h.large]
  have hs := sine_valid hf
  have hs' := sine_valid hg
  have hx : (micro s.a*(√(mass k)*u))^2 ≤ fineUnit ((s.a*y)^2) := by
    rw [show fineUnit ((s.a*y)^2) = (micro s.a*micro y)^2 by
      unfold fineUnit micro; push_cast; ring]
    exact pow_le_pow_left₀ (mul_nonneg h.odd (by positivity))
      (mul_le_mul_of_nonneg_left hh h.odd) 2
  obtain ⟨hl,hm⟩ := arg_floor s.c x 0
  rw [show micro 0 = 0 by norm_num [micro],sub_zero] at hm
  have hd := hm.trans (max_le (mul_nonneg h.rest (by positivity))
    (mul_le_mul_of_nonneg_left hy h.rest))
  have ht' := pow_le_pow_left₀ hl hd 2
  rw [mul_pow (micro s.c),mul_pow (√(mass k)),sq_sqrt hp.le,← mul_assoc] at ht'
  have he := p.delete h.unit hu ht hs hs' hx hl ht'
  have hj : √(s.j:ℝ) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by
    norm_num; exact_mod_cast h.count⟩
  have hr : 0 ≤ micro b := nonneg_of_mul_nonneg_left
    (le_trans (by norm_num) h.radius) (sqrt_pos.mpr hp)
  have hb : 1.04*u ≤ micro b*micro y := by
    linarith only [mul_le_mul_of_nonneg_left hh hr,mul_le_mul_of_nonneg_right h.radius hu]
  have ho := he.trans (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_right hj hs'.2.1) _)
    (bell_grid _) (bell_pos _).le (by have := hs'.2.1; have := hs.2.1; positivity))
  have hm' := (reflected_trig hu ht).2
  have hn : 0 < |sin (π/2-u)| := abs_pos.mpr
    (sin_pos_of_pos_of_lt_pi (by linarith only [ht,pi_pos]) (by linarith only [hu,pi_pos])).ne'
  refine (neg_le_abs _).trans ?_
  rw [driftIntegrand,abs_div,abs_mul,div_le_iff₀ hn]
  exact (mul_le_mul ho (hm'.trans (mul_le_mul_of_nonneg_right hb hn.le))
    (abs_nonneg _) ((abs_nonneg _).trans ho)).trans_eq (by ring)

end PairInput
end
end Halfspace.Two.Test
