import Half.TestArcBound

/-! # Rescaling the Fourier integral to a unit block -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ}

def endpointX (k : Fin n → ℤ) := √(mass k) * (π/2)
def unitBlock (k : Fin n → ℤ) := hat (vec k)

lemma area_pos : 0 < area := by unfold area; positivity

lemma scale_area (hd : 0 < mass k) :
    2 * area * normFactor k = √(mass k) * π := by
  apply (sq_eq_sq₀ (by have := area_pos; have := norm_pos hd; positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,area,sq_sqrt (by positivity),norm_sq hd,sq_sqrt hd.le]
  ring

lemma rescale (hd : 0 < mass k) (F : (Fin n → ℝ) → ℝ) :
    (∫ x in -(endpointX k)..endpointX k, F (x • unitBlock k)) =
      √(mass k) * ∫ t in -(π/2)..π/2, F (t • vec k) := by
  have hs := sqrt_pos.mpr hd
  have he (t : ℝ) : (√(mass k)*t) • unitBlock k = t • vec k := by
    change _ • ((√(mass k))⁻¹ • vec k) = _
    rw [smul_smul,mul_comm _ t,mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
  have h := integral_comp_mul_left (a := -(π/2)) (b := π/2)
    (fun x : ℝ => F (x • unitBlock k)) hs.ne'
  simp only [he,mul_neg,smul_eq_mul] at h
  rw [h,mul_inv_cancel_left₀ hs.ne']
  rfl

lemma first_half {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) (X : ℝ) :
    (∫ x in -X..X, f x) = 2 * ∫ x in (0:ℝ)..X, f x := by
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable (-X) 0)
    (hf.intervalIntegrable 0 X),two_mul]
  have h := integral_comp_neg (a := 0) (b := X) f
  simp only [he,neg_zero] at h
  rw [h]

lemma normalized (hd : 0 < mass k) (he : EvenForm k) (f : Cube n → ℝ) :
    (∫ x in (0:ℝ)..endpointX k, Ex (fun y => f y * cos (lin (x • unitBlock k) y))) =
      tied k f * area := by
  have h := rescale hd (fun b => Ex fun y => f y * cos (lin b y))
  have hc : Continuous fun x : ℝ => Ex fun y => f y * cos (lin (x • unitBlock k) y) := by
    simp only [Ex,lin_smul]; fun_prop
  rw [first_half hc (by intro x; simp only [lin_smul,neg_mul,cos_neg])] at h
  have h' := integral_ties he f (fun _ => 0)
  simp only [add_zero,cos_zero,mul_one] at h'
  simp only [lin_smul] at h ⊢
  rw [h', ← mul_assoc, ← scale_area hd] at h
  unfold tied
  linarith only [h]

lemma normalized_phi (hd : 0 < mass k) (he : EvenForm k) :
    (∫ x in (0:ℝ)..endpointX k, phi (x • unitBlock k)) = normFactor k * prob k * area := by
  simpa only [one_mul,phi_eq,tied,prob] using normalized hd he (fun _ => 1)

lemma normalized_second (hd : 0 < mass k) (he : EvenForm k) (v : Fin n → ℝ) :
    (∫ x in (0:ℝ)..endpointX k, integrand (x • unitBlock k) v) =
      tied k (fun y => lin v y ^ 2) * area :=
  normalized hd he (fun y => lin v y ^ 2)

end
end Halfspace.Two.Test
