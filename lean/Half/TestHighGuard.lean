import Half.TestHighLine

/-! # Integer certificates for physical middle-arc rectangles -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {x y a b r p m z : ℤ} {C : ℝ} {f : ℝ → ℝ}

def lineGuard (r x y a b p m : ℤ) : Bool :=
  decide (400000 ≤ x ∧ x ≤ y ∧ y ≤ 1310000 ∧ 0 ≤ p ∧
    0 ≤ a ∧ a ≤ 2*x ∧ a ≤ 3141590-2*y ∧ 0 ≤ b ∧ b ≤ 3*x ∧
    (b ≤ 3141590-3*y ∨ b ≤ 3*x-3141600 ∨ b = 0) ∧
    m^2+308*p*(r-10) ≤ 308*x^2 ∧
    4*(m^2+308*p*(r-40)) ≤ 308*a^2 ∧
    9*(m^2+308*p*(r-90)) ≤ 308*b^2 ∧
    m^2+308*p*(r-160) ≤ 0 ∧ 3630000 ≤ m ∧ (5080000 ≤ m ∨ 940000 ≤ x))

lemma line_valid (h : lineGuard r x y a b p m = true) :
    Support (micro x) (micro y) (micro a) (micro b) (r/10) (10*pico p) (micro m) ∧
    micro x ≤ micro y ∧ 3.63 ≤ micro m ∧ (5.08 ≤ micro m ∨ 0.94 ≤ micro x) := by
  have he : (400000:ℝ) ≤ x ∧ (x:ℝ) ≤ y ∧ (y:ℝ) ≤ 1310000 ∧ (0:ℝ) ≤ p ∧
      (0:ℝ) ≤ a ∧ (a:ℝ) ≤ 2*x ∧ (a:ℝ) ≤ 3141590-2*y ∧ (0:ℝ) ≤ b ∧ (b:ℝ) ≤ 3*x ∧
      ((b:ℝ) ≤ 3141590-3*y ∨ (b:ℝ) ≤ 3*x-3141600 ∨ (b:ℝ) = 0) ∧
      (m:ℝ)^2+308*p*((r:ℝ)-10) ≤ 308*(x:ℝ)^2 ∧
      4*((m:ℝ)^2+308*p*((r:ℝ)-40)) ≤ 308*(a:ℝ)^2 ∧
      9*((m:ℝ)^2+308*p*((r:ℝ)-90)) ≤ 308*(b:ℝ)^2 ∧
      (m:ℝ)^2+308*p*((r:ℝ)-160) ≤ 0 ∧ (3630000:ℝ) ≤ m ∧
      ((5080000:ℝ) ≤ m ∨ (940000:ℝ) ≤ x) := by
    unfold lineGuard at h
    exact_mod_cast of_decide_eq_true h
  obtain ⟨hl,hxy,hr,hp,ha,ha₁,ha₂,hb,hb₁,hb₂,h₁,h₂,h₃,h₄,hm,ht⟩ := he
  unfold micro pico
  refine ⟨⟨by linarith only [hl],by linarith only [hr],by linarith only [hp],
    by linarith only [ha],by linarith only [ha₁],by linarith only [ha₂],
    by linarith only [hb],by linarith only [hb₁],?_,by linarith only [h₁],
    by linarith only [h₂],by linarith only [h₃],by linarith only [h₄]⟩,
    by linarith only [hxy],by linarith only [hm],?_⟩
  · exact hb₂.imp (fun h => by linarith only [h])
      (fun h => h.imp (fun h => by linarith only [h]) (fun h => by linarith only [h]))
  exact ht.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])

def Outside (k : Fin n → ℤ) (z C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0.4:ℝ) (π/2), ∀ u : ℝ, 3.63 ≤ u → (5.08 ≤ u ∨ 0.94 ≤ t) →
    u^2 ≤ distanceSq (t • vec k) → f t ≤ C*bell (u-z)

structure ArcInput (k : Fin n → ℤ) (r z : ℤ) (C : ℝ) (f : ℝ → ℝ) : Prop where
  large : 308 ≤ mass k
  ratio : ∑ i, vec k i ^ 4 ≤ ((r:ℝ)/10)*mass k
  pos : 0 ≤ C
  lo : 0 ≤ micro z
  hi : micro z ≤ 1.3
  integ : IntervalIntegrable f MeasureTheory.volume 0 (π/2)
  bound : Outside k (micro z) C f

lemma scaled_bell {u d w : ℝ} (hd : 308 ≤ d) (hu : 3.63 ≤ u)
    (hw : 0 ≤ w) (hw' : w ≤ 1.3) :
    √d * bell (u*√d/√308-w) ≤ 17.55*bell (u-w) := by
  have hp : 0 < d := by linarith
  have he : √308 ≤ √d := sqrt_le_sqrt hd
  have hs : √308 ≤ 17.55 := (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have h₁ : u ≤ u*√d/√308 := (le_div_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left he (by linarith))
  have h₂ := bell_weight_anti (by linarith : 1 ≤ u-w) (sub_le_sub_right h₁ w)
  have h₃ : (u-w)*√d ≤ √308*(u*√d/√308-w) := by
    rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he hw]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < u-w)
  linarith only [mul_le_mul_of_nonneg_right h₃ (bell_pos (u*√d/√308-w)).le,
    mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg 308),
    mul_le_mul_of_nonneg_right hs (mul_nonneg (by linarith : 0 ≤ u-w) (bell_pos (u-w)).le)]

namespace ArcInput
variable (h : ArcInput k r z C f)
include h

lemma part {u v : ℝ} (hu : 0.4 ≤ u) (hv : v ≤ 1.31) (hh : u ≤ v) :
    IntervalIntegrable f MeasureTheory.volume u v :=
  sub_arc h.integ (by linarith) hh (by linarith only [hv,pi_gt_three])

lemma cell (hc : lineGuard r x y a b p m = true) :
    √(mass k)*(∫ t in micro x..micro y, f t) ≤
      C*17.55*atto (costUnit x y ((m-z)^2)) := by
  obtain ⟨hl,hxy,hm,ht⟩ := line_valid hc
  have h₁ (t : ℝ) (hh : t ∈ Set.Icc (micro x) (micro y)) :
      √(mass k)*f t ≤ C*17.55*pico (upperExp ((m-z)^2)) := by
    have hd := h.large
    have hp : 0 < mass k := by linarith
    let u := micro m*√(mass k)/√308
    have hm' : micro m ≤ u := (le_div_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd) (by linarith))
    have he : u^2 ≤ distanceSq (t • vec k) := by
      unfold u
      rw [div_pow,mul_pow,sq_sqrt hp.le,sq_sqrt (by norm_num),div_le_iff₀ (by norm_num),mul_comm _ 308]
      exact hl.floor h.ratio hh
    have hf := h.bound t ⟨hl.left.trans hh.1,hh.2.trans (hl.right.trans (by linarith [pi_gt_three]))⟩
      u (hm.trans hm') (ht.imp (·.trans hm') (·.trans hh.1)) he
    have hb := bell_grid (m-z)
    rw [show micro (m-z) = micro m - micro z by unfold micro; push_cast; ring] at hb
    have hs : √(mass k)*bell (u-micro z) ≤ 17.55*bell (micro m-micro z) :=
      scaled_bell hd hm h.lo h.hi
    linarith only [mul_le_mul_of_nonneg_left hf (sqrt_nonneg (mass k)),
      mul_le_mul_of_nonneg_left hs h.pos,mul_le_mul_of_nonneg_left hb h.pos]
  rw [← integral_const_mul]
  refine (integral_mono_on hxy ((h.part hl.left hl.right hxy).const_mul _) intervalIntegrable_const h₁).trans_eq ?_
  rw [integral_const,smul_eq_mul]
  unfold costUnit atto pico micro
  push_cast
  ring

end ArcInput
end
end Halfspace.Two.Test
