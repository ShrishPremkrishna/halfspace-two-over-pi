import Half.TestArcs

/-! # The integrated covariance estimates in normalized variables -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {b v : Fin n → ℝ} {s R m X e : ℝ}

lemma continuous_phi (b : Fin n → ℝ) : Continuous fun x : ℝ => phi (x • b) := by
  unfold phi
  simp only [Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma continuous_second (b v : Fin n → ℝ) :
    Continuous fun x : ℝ => integrand (x • b) v := by
  simp only [integrand, Ex, lin_smul]
  fun_prop

structure ArcData (b : Fin n → ℝ) (s R m X : ℝ) where
  unit : dot b b = 1
  pos : 0 ≤ s
  fourth : 0 ≤ R
  bound : ∀ i, b i^2 ≤ s
  sum : ∑ i, b i^4 ≤ R
  subset : Finset (Fin n)
  zero : 0 ≤ m
  equal : ∀ i ∈ subset, b i^2 = m
  many : 0.5076 + 2*m ≤ subset.card*m
  endpoint : m*X^2 ≤ 1.77^2

theorem ArcData.integrate (h : ArcData b s R m X) (t : Cuts s X e)
    (hv : dot v v = 1) (ho : dot b v = 0) :
    (∫ x in (0:ℝ)..X, phi (x • b)) - (7*s*R+e)*area ≤
      (∫ x in (0:ℝ)..X, integrand (x • b) v) ∧
    (∫ x in (0:ℝ)..X, integrand (x • b) v) ≤ (1+s+5.5*s^2+e)*area := by
  have hi (x : ℝ) (hx : x ∈ Set.Icc 0 t.a) :=
    inner_scaled h.unit hv ho h.pos h.bound
      ((mul_le_mul t.le (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg x)
        (h.pos.trans t.le)).trans t.small) h.sum
  have hm (x : ℝ) (hx : x ∈ Set.Icc t.a t.d) :=
    middle_scaled h.unit hv (h.pos.trans t.le) (fun i => (h.bound i).trans t.le)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (t.pos.le.trans hx.1) hx.2 2)
        (h.pos.trans t.le)).trans t.medium)
  have hf (x : ℝ) (hx : x ∈ Set.Icc t.d X) :=
    last_scaled h.unit hv h.subset h.zero h.equal h.many
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        ((t.pos.le.trans t.order).trans hx.1) hx.2 2) h.zero).trans h.endpoint)
  have hc : Continuous fun x : ℝ => phi (x • b) - integrand (x • b) v :=
    (continuous_phi b).sub (continuous_second b v)
  constructor
  · have hh := t.combine hc
      (lower_arc t.pos.le h.pos h.fourth hc fun x hx => sub_le_comm.mp (hi x hx).1)
      (fun x hx => (hm x hx).1) (fun x hx => (hf x hx).1)
    rw [integral_sub ((continuous_phi b).intervalIntegrable _ _)
      ((continuous_second b v).intervalIntegrable _ _)] at hh
    exact sub_le_comm.mp hh
  exact t.combine (continuous_second b v)
    (upper_arc t.pos.le h.pos (continuous_second b v) fun x hx => (hi x hx).2)
    (fun x hx => (hm x hx).2) (fun x hx => (hf x hx).2)

end
end Halfspace.Two.Test
