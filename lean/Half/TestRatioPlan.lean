import Half.TestRatioCancel

/-! # A checkable interval of fourth ratios -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section

structure RatioPlan where
  lo : ℝ
  hi : ℝ
  s : ℝ
  c : ℝ
  err : ℝ
  slope : ℝ
  offset : ℝ
  price : ℝ
  plan : LightPlan
  scalar : Scalar

def RatioPlan.good (a : RatioPlan) (f : ShiftSpec) : Prop :=
  let R := (1+a.hi)/400
  let p := (a.plan.z:ℝ)/a.plan.t
  let y := (a.plan.y:ℝ)/a.plan.t
  let L := (a.scalar.length:ℝ)/a.plan.t
  0 ≤ a.s ∧ a.s ≤ 0.073 ∧
  (a.hi ≤ 8*a.s ∨ (1 ≤ a.s*400 ∧ a.hi ≤ a.s^2*400-a.s)) ∧
  0 < a.c ∧ a.c^2 ≤ 1-a.s ∧ 0 ≤ a.err ∧
  0.4^2*(1/400^3+1.125*a.s^3*a.hi) ≤ (a.err*a.c^5)^2 ∧
  ((a.slope = 1/9 ∧ a.offset = 0) ∨ (0 < a.price ∧
    a.slope = a.price/4 ∧ a.offset = 1/(4800*a.price^3))) ∧
  0.70*a.slope ≤ 0.0814 ∧
  0.49602 - 0.0814*a.lo + 0.70*(a.slope*a.lo+a.offset+a.err+0.00002) < 0.70*y ∧
  0 < p ∧ p ≤ 1-R/2-0.00002 ∧
  1-p+7*a.s*R+0.006 ≤ a.scalar.delta/(a.plan.t:ℝ) ∧
  a.s+5.5*a.s^2+0.006 ≤ a.scalar.eta/(a.plan.t:ℝ) ∧
  1 ≤ L ∧ L^2 + micro f.H^2 ≤ 2 ∧
  micro f.W^2 ≤ 1-a.hi/3 ∧ 0.05 ≤ micro f.H/2 ∧ 0.05 ≤ micro f.V/2 ∧
  a.hi ≤ 2*((micro f.H/2)^4*400-(micro f.H/2)^2) ∧
  a.hi ≤ 4*((micro f.V/2)^4*400-(micro f.V/2)^2) ∧
  micro f.z = 3.6 ∧
  micro baseOrd.J ≤ a.scalar.ordinary/(a.plan.t:ℝ) ∧
  micro f.J ≤ a.scalar.inverse/(a.plan.t:ℝ) ∧
  a.scalar.cancel/(a.plan.t:ℝ) ≤ 0.279

variable {n : ℕ} {k : Fin n → ℤ} {b l : ℝ} {a : RatioPlan} {f : ShiftSpec}

lemma EvenForm.gap (he : EvenForm k) (x : Cube n) (hx : lin (vec k) x ≠ 0) :
    2 ≤ |lin (vec k) x| := by
  obtain ⟨j,hj⟩ := he x
  have hn : j ≠ 0 := by rintro rfl; simp [hj] at hx
  rw [hj,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_mul_of_one_le_right (by norm_num) (by exact_mod_cast Int.one_le_abs hn)

namespace LowData
variable (h : LowData k b l)
include h

lemma interval_cap (hl : l ≤ a.hi) (hs : 0 ≤ a.s)
    (he : a.hi ≤ 8*a.s ∨ (1 ≤ a.s*400 ∧ a.hi ≤ a.s^2*400-a.s)) :
    b^2 ≤ a.s*mass k := by
  rcases he with hh|⟨hu,hr⟩
  · have hb : 9 ≤ b^2 := by nlinarith only [h.three]
    linarith only [h.excess,mul_le_mul_of_nonneg_right (hl.trans hh) h.pos.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
  exact h.cap_sq (by linarith only [hu,mul_le_mul_of_nonneg_left h.large hs])
    (by linarith only [hl,hr,mul_le_mul_of_nonneg_left h.large (sq_nonneg a.s)])

lemma interval_cost (h₀ : a.lo ≤ l) (h₁ : l ≤ a.hi)
    (hs : b^2 ≤ a.s*mass k) (hs' : 0 ≤ a.s) (hc : 0 < a.c) (he : 0 ≤ a.err)
    (ht : 0.4^2*(1/400^3+1.125*a.s^3*a.hi) ≤ (a.err*a.c^5)^2)
    (hu : (a.slope = 1/9 ∧ a.offset = 0) ∨ (0 < a.price ∧
      a.slope = a.price/4 ∧ a.offset = 1/(4800*a.price^3)))
    (hf : 0.70*a.slope ≤ 0.0814)
    (hy : 0.49602-0.0814*a.lo+0.70*(a.slope*a.lo+a.offset+a.err+0.00002) <
      0.70*(a.plan.y/(a.plan.t:ℝ))) :
    0.49602-0.0814*l+0.70*(driftCost k (1+l) (a.c*√(mass k))+0.00002) <
      0.70*(a.plan.y/(a.plan.t:ℝ)) := by
  have hm : driftCost k (1+l) (a.c*√(mass k)) ≤ a.slope*l+a.offset+a.err := by
    rcases hu with ⟨hr,hz⟩|⟨hp,hr,hz⟩
    · rw [hr,hz]
      linarith only [h.ratio_cost hs hs' h₁ hc he ht h.cubic_linear]
    rw [hr,hz]
    refine (h.ratio_cost hs hs' h₁ hc he ht (h.cubic_tangent hp)).trans_eq ?_
    field_simp
    ring
  linarith only [hm,hy,mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr h₀)]

lemma interval_band (hp : a.plan.z/(a.plan.t:ℝ) ≤ normFactor k * prob k)
    (hs : b^2 ≤ a.s*mass k) (hs' : a.s ≤ 0.073)
    (hr : (1+l)/mass k ≤ (1+a.hi)/400)
    (hd : 1-a.plan.z/(a.plan.t:ℝ)+7*a.s*((1+a.hi)/400)+0.006 ≤ a.scalar.delta/(a.plan.t:ℝ))
    (he : a.s+5.5*a.s^2+0.006 ≤ a.scalar.eta/(a.plan.t:ℝ)) :
    Band k (a.scalar.delta/(a.plan.t:ℝ)) (a.scalar.eta/(a.plan.t:ℝ)) := by
  have hu := (div_le_iff₀ h.pos).mpr hs
  have hn := h.geometry.s_pos
  have ha : allowance (b^2/mass k) = 0.006 := ite_eq_left (hu.trans hs')
  apply light_band h.geometry h.even hp
  · rw [ha]
    linarith only [hd,mul_le_mul hu hr h.geometry.R_pos (hn.trans hu)]
  rw [ha]
  linarith only [he,hu,pow_le_pow_left₀ hn hu 2]

theorem of_ratio (h₀ : a.lo ≤ l) (h₁ : l ≤ a.hi)
    (ht : TableEntry f) (hg : a.good f) (hcheck : scalarGuard a.plan a.scalar = true) :
    Stable k 0.70 := by
  obtain ⟨hs,hs',hb,hc,hc',he,he',hu,hf,hy,hp,hp',hδ,hη,hL,hH,hw,h₂,h₄,
    h₂',h₄',hz,hJ,hI,hZ⟩ := hg
  have hm := h.interval_cap h₁ hs hb
  have hn := h.pos
  have hr : (1+l)/mass k ≤ (1+a.hi)/400 := by
    rw [div_le_div_iff₀ hn (by norm_num)]
    linarith only [h₁,mul_le_mul_of_nonneg_left h.large
      (show 0 ≤ 1+a.hi by linarith only [h.nonneg,h₁])]
  have hd : (a.c*√(mass k))^2 ≤ mass k-b^2 := by
    rw [mul_pow,sq_sqrt hn.le]
    linarith only [hm,mul_le_mul_of_nonneg_right hc' hn.le]
  have hbound := h.light_bounds (by positivity) hd (1+l) hp (by linarith only [hr,hp'])
    (h.interval_cost h₀ h₁ hm hs hc he he' hu hf hy)
  have hin := h.ratio_fits (s := f) (by linarith only [hw,h₁]) h₂ h₄ (h₁.trans h₂') (h₁.trans h₄')
  have hlen (w : Fin n → ℝ) (hpair : IsPair w) :=
    hin.length_safe (by linarith only [h.large]) hpair hL hH
  have comp := scalar_valid hcheck
  refine light_test minorant hbound h.even.gap comp
    ⟨h.interval_band hbound.mass_lower hm hs' hr hδ hη,?_,?_,
      fun w hw => (hlen w hw).1,fun w hw => (hlen w hw).2,?_,?_⟩
  · intro v ho hv
    rw [show (1.25:ℝ) = micro baseOrd.z by norm_num [micro,baseOrd]]
    exact (h.base_fits.shift baseOrd_entry h.even hn v ho hv (by simp [baseOrd])).trans hJ
  · intro v ho hv hu _
    rw [← hz]
    exact (hin.shift ht h.even hn v ho hv (fun _ => hu)).trans hI
  · intro w hw
    obtain ⟨s⟩ := pair_data hw
    exact s.joint (h.ratio_cancel s).pos
  intro w hw v ho hv hp
  obtain ⟨s⟩ := pair_data hw
  exact hZ.trans ((h.ratio_cancel s).bound hn (by norm_num) s
    (comp.length.trans_le (hlen w hw).1) ho hv hp)

end LowData
end
end Halfspace.Two.Test
