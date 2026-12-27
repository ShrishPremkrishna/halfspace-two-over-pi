import Half.TestRadial

/-! # Direct fourth-moment test (BlocksShort §§1.1 and 3)

All expectations in the polynomial are conditional on a tie. The
auxiliary function already includes its mixing weight, so several
bounded functions can be combined by addition. -/
namespace Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {f : Cube n → ℝ}
variable {r t g h u a : ℝ}

/-- The error factors as a square times two nonnegative factors. -/
lemma tangent (x : ℝ) (hh : 0 < h) :
    3*h^2*x^2 - x^4 ≤ 2*h^3*|x| := by
  have he : 2*h^3*|x| - (3*h^2*x^2 - x^4) =
      |x| * (|x| + 2*h) * (|x| - h)^2 := by
    nth_rw 1 [show x^4 = (x^2)^2 by ring]
    rw [← sq_abs x]
    ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity :
    0 ≤ |x| * (|x| + 2*h) * (|x| - h)^2))

def moment (k : Fin n → ℤ) (v : Fin n → ℝ) (j : ℕ) : ℝ :=
  cond k fun x => lin v x ^ j

def absMean (k : Fin n → ℤ) (v : Fin n → ℝ) : ℝ :=
  cond k fun x => |lin v x|

def aux (k : Fin n → ℤ) (f : Cube n → ℝ) (v : Fin n → ℝ) : ℝ :=
  cond k fun x => f x * lin v x

def coeff (a h : ℝ) := (1-a)/(2*h^3)

/-- The direct variant uses the fourth moment of V itself. -/
lemma direct_bound (k : Fin n → ℤ) (v : Fin n → ℝ) (hh : 0 < h) (ha : a ≤ 1) :
    coeff a h * (3*h^2*moment k v 2 - moment k v 4) ≤ (1-a)*absMean k v := by
  have hb := cond_mono (k := k) (fun x _ => tangent (lin v x) hh)
  rw [cond_sub, cond_mul, cond_mul] at hb
  unfold coeff moment absMean
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*h^3)]
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ha)]

lemma aux_bound (k : Fin n → ℤ) (v : Fin n → ℝ) (hf : ∀ x, |f x| ≤ a) :
    |aux k f v| ≤ a*absMean k v := by
  unfold aux absMean cond ties
  rw [abs_div, abs_of_nonneg (prob_nonneg k), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (prob_nonneg k)
  refine (abs_Ex_le _).trans ?_
  rw [← Ex_mul_left]
  apply Ex_mono
  intro x
  split
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
  · simp

/-- Young's inequality pays for the residual drift after mixing.
The same algebra works with any other lower bound B for (1-a)M. -/
lemma mix {B D J M : ℝ} (hu : 0 < u) (hb : B ≤ (1-a)*M)
    (hj : |J| ≤ a*M) (hq : g + u/2 + (D-J)^2/(2*u) < B) :
    g + |D| < M := by
  have hy : |D-J| ≤ u/2 + (D-J)^2/(2*u) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*u)]
    nlinarith only [sq_nonneg (|D-J|-u), sq_abs (D-J)]
  have hd : |D| ≤ |D-J| + |J| := by simpa using abs_add_le (D-J) J
  linarith only [hd, hy, hb, hj, hq]

/-- The homogeneous quartic on the perpendicular space, N = dot v v.
The last argument is the fourth moment, or any upper bound for it. -/
def quartic (g u h L N D M₂ M₄ : ℝ) : ℝ :=
  (3*L*h^2*M₂ - (g + u/2)*N - D^2/(2*u))*N - L*M₄

lemma quartic_mono {L N D M₂ M₄ A₂ A₄ : ℝ}
    (hL : 0 ≤ L) (hN : 0 ≤ N) (h₂ : A₂ ≤ M₂) (h₄ : M₄ ≤ A₄) :
    quartic g u h L N D A₂ A₄ ≤ quartic g u h L N D M₂ M₄ := by
  unfold quartic
  exact sub_le_sub (mul_le_mul_of_nonneg_right (sub_le_sub (sub_le_sub
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 3*L*h^2)) le_rfl) le_rfl) hN)
    (mul_le_mul_of_nonneg_left h₄ hL)

lemma of_quartic (hh : 0 < h) (hu : 0 < u) (ha : a ≤ 1) (hf : ∀ x, |f x| ≤ a)
    (hv : dot v v = 1)
    (hq : 0 < quartic g u h (coeff a h) (dot v v) (drift k v / prob k - aux k f v)
      (moment k v 2) (moment k v 4)) :
    g + |drift k v / prob k| < absMean k v := by
  apply mix hu (direct_bound k v hh ha) (aux_bound k v hf)
  rw [quartic, hv] at hq
  linarith only [hq]

/-- Quartic certificate for any signed block, with any number of free signs.
The test radius t, threshold g and all auxiliary parameters are independent
of the profile and can be chosen by the caller. -/
theorem stable (hd : 0 < mass k) (hp : 0 < prob k) (hr : 0 ≤ r) (ht : r ≤ t)
    (hs : √((mass k + t^2)*(2/π)) < F (vec k) + t*(prob k*g))
    (hh : 0 < h) (hu : 0 < u) (ha : a ≤ 1) (hf : ∀ x, |f x| ≤ a)
    (hq : ∀ v, dot (vec k) v = 0 → 0 < dot v v →
      0 < quartic g u h (coeff a h) (dot v v) (drift k v / prob k - aux k f v)
        (moment k v 2) (moment k v 4)) : Stable k r := by
  apply radial hd hr ht (fun hstrict => (hp.ne' (prob_zero hstrict)).elim) hs
  intro v ho hv
  have hb := of_quartic hh hu ha hf hv (hq v ho (by rw [hv]; norm_num))
  have hl := (add_le_add le_rfl (neg_le_abs (drift k v / prob k))).trans hb.le
  unfold absMean cond at hl
  rw [← sub_eq_add_neg, sub_le_iff_le_add, ← add_div, le_div_iff₀ hp] at hl
  linarith only [hl]

end
end Halfspace.Two.Test
