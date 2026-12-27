import Half.SelOriginSum

/-! # Two lower envelopes for the distance to the lattice

Scale the fourth root of the mass by √β. The low branch minimizes a
quartic. For the high branch split at one and use both score bounds. -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma fourth_mono {x y : ℝ} (hy : 0 ≤ y) (h : x^4 ≤ y^4) : x ≤ y := by
  apply le_of_sq_le_sq _ hy
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rwa [← pow_mul,← pow_mul]

lemma quartic_low {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    -(27/16)*s^4 ≤ t^4-2*s*t^3 := by
  linarith only [mul_nonneg (sq_nonneg (t-3*s/2))
    (show 0 ≤ t^2+s*t+3*s^2/4 by positivity)]

lemma quartic_high {s t y : ℝ} (hs : 2/3 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t)
    (hy : y ≤ t^2) (hy' : y ≤ t^3) : 1-2*s ≤ t^4-2*s*y := by
  have h₀ : 0 ≤ 2*s := by linarith
  rcases le_total t 1 with h|h
  · have hh : t^3 ≤ 1 := by simpa using pow_le_pow_left₀ ht h 3
    linarith only [mul_nonneg (sq_nonneg (t-1))
      (show 0 ≤ t^2+2*t/3+1/3 by positivity),
      mul_nonneg (show 0 ≤ 2*s-4/3 by linarith) (sub_nonneg.mpr hh),
      mul_le_mul_of_nonneg_left hy' h₀]
  · linarith only [mul_le_mul_of_nonneg_left hy h₀,
      mul_nonneg (show 0 ≤ t^2-1 by nlinarith) (show 0 ≤ t^2+1-2*s by nlinarith)]

variable {n : ℕ} {a : Fin n → ℝ} {H β x : ℝ}

lemma scaled_distance (ha : Path.Normalized a H β) (x : ℝ) :
    ∃ t y : ℝ, 0 ≤ t ∧ y ≤ t^2 ∧ y ≤ t^3 ∧
      β^2*distSq a x = (β*x)^2+t^4-2*(β*x)*y := by
  let k := nearest a x
  let t := √(√(β^2 * mass k))
  have hm := mass_nonneg k
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht' : t^4 = β^2*mass k := by
    rw [show t^4 = (t^2)^2 by ring]
    unfold t
    rw [sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]
  refine ⟨t,β*score a k,ht,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [mul_pow,← pow_mul,ht']
    exact mul_le_mul_of_nonneg_left (score_sq ha.unit _) (sq_nonneg _)
  · apply fourth_mono (by positivity)
    have hh := score_fourth a k
    rw [ha.moment] at hh
    rw [mul_pow,← pow_mul,mul_comm (3:ℕ),pow_mul,ht']
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ β^4)).trans_eq (by ring)
  · rw [ht',distSq_split ha.unit]
    unfold score k
    ring

lemma floor_dist_low (ha : Path.Normalized a H β) (hx : 0 ≤ x) :
    x^2*(1-27*(β*x)^2/16) ≤ distSq a x := by
  have hp := ha.positive
  obtain ⟨t,y,ht,_,hy,he⟩ := scaled_distance ha x
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [he]
  linarith only [quartic_low (show 0 ≤ β*x by positivity) ht,
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*(β*x) by positivity)]

lemma floor_dist_high (ha : Path.Normalized a H β) (hs : 2/3 ≤ β*x) (hu : β*x ≤ 1) :
    (1-β*x)^2/β^2 ≤ distSq a x := by
  obtain ⟨t,y,ht,hy,hy',he⟩ := scaled_distance ha x
  rw [div_le_iff₀ (sq_pos_of_pos ha.positive),mul_comm (distSq a x),he]
  linarith only [quartic_high hs hu ht hy hy']

lemma four_mass_gap {d q w : ℝ} (hd : 4 ≤ d) (hq : 0 ≤ q) (hu : q ≤ 8/3)
    (hw : w^4*64 ≤ d^3*q^4) : 4-2*q ≤ d-2*w := by
  have hp : 0 ≤ d := by linarith
  have h : 1024*d^3 ≤ (3*d+4)^4 := by
    linarith only [mul_nonneg (sq_nonneg (d-4))
      (show 0 ≤ 81*d^2+56*d+16 by positivity)]
  have h' : w ≤ (3*d+4)*q/16 := by
    apply fourth_mono (by positivity)
    linarith only [hw,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ q^4)]
  linarith only [h',mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hd)]

lemma floor_mass (ha : Path.Normalized a H β) (hx : 1/(2*H) < x)
    (hp : 0 < product a x) :
    2 ≤ mass (nearest a x) ∧ (mass (nearest a x) = 2 ∨ 4 ≤ mass (nearest a x)) ∧
    mass (nearest a x) < 2*x*score a (nearest a x) := by
  have hh := ha.positive.trans_le ha.bounds.2
  obtain ⟨i,hi⟩ := ha.attained
  have hx' := (div_lt_iff₀ (by positivity : 0 < 2*H)).mp hx
  have hm := mass_pos_of_score (positive_score ha.nonneg
    ((by positivity : 0 ≤ 1/(2*H)).trans hx.le)
    (show 1/2 ≤ x*a i by rw [hi]; linarith))
  have hs := (abs_lt.mp (project_product hp hm).1).1
  rw [lt_div_iff₀ hm,miss,dot_sub_left,dot_smul_left,← mass] at hs
  obtain ⟨d,hd⟩ := mass_even (positive_even hp)
  have h0 : 0 < (d:ℝ) := by linarith
  have h1 : 1 ≤ d := Nat.cast_pos.mp h0
  refine ⟨?_,?_,?_⟩
  · linarith [show (1:ℝ) ≤ d by exact_mod_cast h1]
  · rcases h1.eq_or_lt with h|h
    · left; simp [hd,← h]
    · right; linarith [show (2:ℝ) ≤ d by exact_mod_cast (show 2 ≤ d by omega)]
  · unfold score
    linarith

end
end Halfspace.Two.Sel.Middle
