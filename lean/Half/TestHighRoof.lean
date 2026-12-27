import Half.TestHighEnvelope

/-! # A V-shaped lower bound at the reflected endpoint -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {r c s a w m x u : ℝ}

structure Roof (r c s a w m : ℝ) : Prop where
  coeff : 24*c^2 ≤ 25-r
  price : 24^3*r ≤ 308*s^4
  pos : 0 ≤ s
  center : 0 ≤ a
  slope : 0 < w
  width : w ≤ c
  reach : (3.1416*s)*a ≤ 59.21
  tangent : 2*(c+w)*c*a ≤ 3.1416*s
  base : 3.63 ≤ m
  peak : m ≤ c*a

namespace Roof
variable (h : Roof r c s a w m)
include h

lemma shape {G : ℝ} (hb : (c*x)^2 ≤ G) (he : (c*x)^2+59.21-3.1416*s*x ≤ G) :
    (m+w*|x-a|)^2 ≤ G := by
  have hp : 0 ≤ m+w*|x-a| :=
    add_nonneg (by linarith only [h.base]) (mul_nonneg h.slope.le (abs_nonneg _))
  rcases le_total a x with hx|hx
  · refine (pow_le_pow_left₀ hp ?_ 2).trans hb
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith only [h.peak,mul_le_mul_of_nonneg_right h.width (sub_nonneg.mpr hx)]
  refine (pow_le_pow_left₀ hp (add_le_add_left h.peak _) 2).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hx)]
  have hs := pow_le_pow_left₀ h.slope.le h.width 2
  linarith only [he,h.reach,mul_le_mul_of_nonneg_right h.tangent (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (a-x))]

lemma selection (hd : 308 ≤ mass k) (hr : ∑ i, vec k i ^ 4 ≤ r*mass k)
    (S : Finset (Fin n)) (hs : S.card = 24) :
    ∑ i ∈ S, |vec k i| ≤ s*√(mass k) := by
  have h₁ := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |vec k i|)
  have h₂ := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => vec k i ^ 2)
  have hh : ∑ i ∈ S, vec k i ^ 4 ≤ r*mass k :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity)).trans hr
  simp only [one_mul,one_pow,sq_abs,← pow_mul,sum_const,nsmul_eq_mul,mul_one,hs] at h₁ h₂
  norm_num at h₁ h₂
  have hp : 0 ≤ mass k := by linarith
  apply le_of_sq_le_sq _ (mul_nonneg h.pos (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt hp]
  refine h₁.trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h₂,hh,mul_le_mul_of_nonneg_right h.price hp,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ s^4*mass k by positivity)]

lemma endpoint (hd : 308 ≤ mass k) (hr : ∑ i, vec k i ^ 4 ≤ r*mass k)
    (hq : 24 ≤ odds k) (hu : 0 ≤ u) (ht : u ≤ π/12) :
    (m+w*|√(mass k)*u-a|)^2 ≤ distanceSq ((π/2-u) • vec k) := by
  obtain ⟨S,ho,hs⟩ := exists_subset_card_eq
    (show 24 ≤ (univ.filter fun i => k i%2 = 1).card from hq)
  have he := reflected_sum hu (by norm_num : (1:ℝ) < 25) (reflect_four hu ht)
    S (fun i h => (mem_filter.mp (ho h)).2)
  have hb := reflected_sum (k := k) hu (by norm_num : (1:ℝ) < 25)
    (reflect_four hu ht) ∅ (by simp)
  rw [hs] at he
  norm_num at he hb
  have hp : 0 ≤ mass k := by linarith
  have hm : (c*(√(mass k)*u))^2 ≤ ((25*mass k-∑ i, vec k i ^ 4)/(25-1))*u^2 := by
    rw [mul_pow,mul_pow,sq_sqrt hp]
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg u),
      mul_le_mul_of_nonneg_right h.coeff (mul_nonneg hp (sq_nonneg u))]
  apply h.shape
  · linarith only [hm,hb]
  have hl := mul_le_mul (by linarith only [pi_lt_d6] : π ≤ 3.1416) (h.selection hd hr S hs)
    (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  linarith only [hm,he,mul_le_mul_of_nonneg_right hl hu,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14159) (by linarith only [pi_gt_d6] : 3.14159 ≤ π) 2]

end Roof
end
end Halfspace.Two.Test
