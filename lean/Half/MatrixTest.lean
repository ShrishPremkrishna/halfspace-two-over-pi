import Half.EdgeAbsorb
import Half.CountTarget

/-! # A scalar sufficient test for a mixed block

W is the squared norm along the normalized contrast of the two
group means. The input cap permits the tilt test on the complement. -/
namespace Halfspace.Two.Sample
open G Halfspace.Two.Count Real
noncomputable section
variable {h m q : ℕ} {a D Z r cap : ℝ}

def Meets (h m x T U a D Z cap : ℝ) : Prop :=
  ∀ A B W F : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ W → 0 ≤ F → A+B+W+F = 1 → W ≤ cap →
    let C := (4*h+m)/(m*h)*W
    Z ≤ 4*h+m+2*h*x + (3*a^2*lower h m T A B C F - upper h m T U A B C F)/(4*a^3)
      - D*(1+W)/2

structure Check (h m : ℕ) (a D Z cap : ℝ) : Prop where
  heavy_pos : 0 < (heavy h (t₁ h m) (t₂ h m)).g
  light_pos : 0 < (light m (t₁ h m) (t₂ h m)).g
  trial : 0 < a
  nonneg : 0 ≤ D
  drift : Count.ratio h m ^ 2 * (h*m/(4*h+m:ℝ)) ≤ 2*D^2
  threshold : √((4*h+m+1/2)*(2/π)) < tieMass h m * Z
  test : Meets h m (Count.ratio h m) (t₁ h m) (t₂ h m) a D Z cap

lemma drift_price {x k : ℝ} (hd : 0 ≤ D) (hk : 0 ≤ k) (hx : x^2*k ≤ 2*D^2) (c : ℝ) :
    -(D*(1+c^2*k)) ≤ √2*x*k*c := by
  rw [neg_le]
  apply le_of_sq_le_sq _ (by positivity)
  have ht := mul_le_mul_of_nonneg_right hx (show 0 ≤ 2*c^2*k by positivity)
  rw [neg_sq,mul_pow,mul_pow,mul_pow,sq_sqrt (by norm_num)]
  linarith only [ht,sq_nonneg (D*(1-c^2*k))]

lemma combine {p x k c E Y d : ℝ} (ha : 0 < a) (hp : 0 ≤ p)
    (hs : p*E ≤ 2*a^3*(√2*Y))
    (hd : -(D*(1+c^2*k)) ≤ √2*x*k*c)
    (he : Z ≤ d+E/(4*a^3)-D*(1+c^2*k)/2) :
    √2*(p*Z-p*d) ≤ p*x*k*c+Y := by
  have hu : p*(E/(4*a^3)) ≤ √2*Y/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hs]
  have hr : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < √2 by positivity)
  rw [← mul_assoc,hr]
  linarith only [hu,mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left hd hp]

lemma Check.bound (s : Check h m a D Z cap) (hh : 2 ≤ h) (hm : 2 ≤ m) (he : Even m)
    (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) (g : Groups v u b)
    (hc : δ v u^2*(h*m/(4*h+m:ℝ)) ≤ cap) :
    √2*(tieMass h m*Z-twoMean h m) ≤
      (offMean h m-2*h*twoMean h m/(4*(h:ℝ)+m))*δ v u + tieAbs v u b := by
  let K := h*m/(4*h+m:ℝ)
  have hk : 0 < K := by unfold K; positivity
  have ht := s.test (dot (centered u) (centered u)) (dot (centered v) (centered v))
    (δ v u ^ 2*K) (dot b b) (dot_self_nonneg _) (dot_self_nonneg _) (by positivity)
    (dot_self_nonneg _) (by unfold K; rw [← mul_div_assoc,← mul_assoc (δ v u^2)]; linarith only [g.energy (by omega) (by omega)]) hc
  have hC : (4*h+m:ℝ)/(m*h)*(δ v u ^ 2*K) = δ v u ^ 2 := by
    unfold K; field_simp
  dsimp only at ht
  rw [hC] at ht
  rw [drift_eq (by omega) hm he,mean_eq (by omega) hm he]
  exact combine s.trial (tie_pos hm he).le (matrix hh hm he v u b s.trial s.heavy_pos s.light_pos)
    (drift_price s.nonneg hk.le s.drift _) ht

lemma Check.trial_length (s : Check h m a D Z cap) :
    √((4*h+m+(1/√2)^2)*(2/π)) <
      twoMean h m + 1/√2*(√2*(tieMass h m*Z-twoMean h m)) := by
  rw [div_pow,one_pow,sq_sqrt (by norm_num),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [s.threshold]

lemma length_le (hr : r ≤ 0.7) : r ≤ 1/√2 := by
  apply hr.trans
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_sqrt (by norm_num)]
  norm_num

theorem Check.win (s : Check h m a D Z 1) (hh : 2 ≤ h) (hm : 2 ≤ m) (he : Even m)
    (hr : r ≤ 0.7) : MixedAt h m r := by
  refine mixed_radial_at (by omega) hm (length_le hr) ?_ s.trial_length
  intro q v u b g
  apply s.bound hh hm he v u b g
  rw [← mul_div_assoc,← mul_assoc (δ v u^2)]
  linarith only [g.energy (by omega) (by omega),dot_self_nonneg (centered v),
    dot_self_nonneg (centered u),dot_self_nonneg b]

end
end Halfspace.Two.Sample
