import Half.TestKernels
import Half.TestNormalize
import Half.Wallis

/-! # Fourier formulas for the first moment and strict drift -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
open MeasureTheory (volume)
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {d : ℝ}

lemma HalfIntegral.expect {f : Cube n → ℝ → ℝ} {a : Cube n → ℝ}
    (h : ∀ x, HalfIntegral (f x) (a x)) :
    HalfIntegral (fun t => Ex fun x => f x t) (Ex a) := by
  unfold Ex
  have hi := fun x (_ : x ∈ (univ : Finset (Cube n))) => (h x).integrable
  constructor
  · convert (IntervalIntegrable.sum _ hi).div_const (2^n:ℝ) using 1
    funext t
    rw [Finset.sum_apply]
  rw [integral_div,integral_finsetSum hi]
  simp only [fun x => (h x).value,← mul_sum,mul_div_assoc]

def driftProduct (k : Fin n → ℤ) (v : Fin n → ℝ) (t : ℝ) :=
  Ex fun x => lin v x * sin (t * lin (vec k) x)

def driftIntegrand (k : Fin n → ℤ) (v : Fin n → ℝ) (t : ℝ) :=
  driftProduct k v t * cos t / sin t

def meanIntegrand (k : Fin n → ℤ) (t : ℝ) :=
  (1-phi (t • vec k))/sin t^2

lemma drift_inversion (he : EvenForm k) (v : Fin n → ℝ) :
    HalfIntegral (driftIntegrand k v) (drift k v) := by
  refine (HalfIntegral.expect (fun x => (kernel_even (he x)).1.scale (lin v x))).replace ?_ ?_
  · intro t _ _
    unfold driftIntegrand driftProduct signKernel
    rw [← Ex_mul_right,← Ex_div]
    exact Ex_congr fun x => by ring
  exact Ex_congr fun x => mul_comm _ _

lemma mean_inversion (he : EvenForm k) : HalfIntegral (meanIntegrand k) (F (vec k)) := by
  refine (HalfIntegral.expect (fun x => (kernel_even (he x)).2)).replace ?_ rfl
  intro t _ _
  simp only [absKernel,meanIntegrand,← phi_eq,lin_smul,Ex_div,Ex_sub,Ex_const]

def flatIntegrand (d t : ℝ) := (1-|cos t|^d)/sin t^2

lemma flat_inversion (hd : 1 < d) :
    HalfIntegral (flatIntegrand d) (d*pm d) := by
  obtain ⟨hi,he⟩ := int_cos_div_sin hd
  have ha : IntervalIntegrable (flatIntegrand d) volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mpr hi
  have hm : (∫ t in (0:ℝ)..π, flatIntegrand d t) = d*(π*pm d) := by
    rw [integral_of_le pi_pos.le]
    exact he
  have h₁ := ha.mono_set (show Set.uIcc 0 (π/2) ⊆ Set.uIcc 0 π by
    rw [Set.uIcc_of_le (by positivity),Set.uIcc_of_le pi_pos.le]
    exact Set.Icc_subset_Icc le_rfl (by linarith [pi_pos]))
  have h₂ := ha.mono_set (show Set.uIcc (π/2) π ⊆ Set.uIcc 0 π by
    rw [Set.uIcc_of_le (by linarith [pi_pos]),Set.uIcc_of_le pi_pos.le]
    exact Set.Icc_subset_Icc (by positivity) le_rfl)
  have hs := integral_comp_sub_left (a := 0) (b := π/2) (flatIntegrand d) π
  simp only [flatIntegrand,cos_pi_sub,sin_pi_sub,abs_neg,sub_zero,
    show π-π/2 = π/2 by ring] at hs
  rw [← integral_add_adjacent_intervals h₁ h₂] at hm
  refine ⟨h₁,?_⟩
  unfold flatIntegrand at *
  linarith only [hm,hs]

def gainIntegrand (k : Fin n → ℤ) (t : ℝ) :=
  (|cos t|^(mass k)-phi (t • vec k))/sin t^2

lemma gain_inversion (he : EvenForm k) (hd : 1 < mass k) :
    HalfIntegral (gainIntegrand k) (F (vec k) - mass k * pm (mass k)) := by
  refine ((mean_inversion he).add ((flat_inversion hd).scale (-1))).replace ?_ (by ring)
  intro t _ _
  unfold meanIntegrand flatIntegrand gainIntegrand
  ring

end
end Halfspace.Two.Test
