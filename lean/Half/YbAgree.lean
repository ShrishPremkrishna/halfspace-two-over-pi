import Half.YbExchange

/-! # A uniform first moment on the event of equal slice bits -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {i j : Fin n} {u : Fin n → ℝ} {v : Fin q → ℝ}

def swappedU (i : Fin n) (u : Fin n → ℝ) :=
  ((n:ℝ)/2 - 2) • u + unitC i (n*u i)

lemma swapped_bound (he : Even n) (hij : i ≠ j) (hu : ∑ l, u l = 0) (hr : u i = u j)
    (v : Fin q → ℝ) :
    E (fun x y => |form (swappedU i u) (((n:ℝ)/2-1) • v) x y| * mismatch i j x) ≤
      n/2 * E (fun x y => |form u v x y| * matchBit i j x) := by
  rw [← marked_mean he hij]
  refine E_mono fun x y => ?_
  by_cases h : x.val i = x.val j
  · rw [show mismatch i j x = 0 by simp [mismatch, h], mul_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  refine le_trans ?_ (abs_sum_le_sum_abs _ _)
  have hm : mismatch i j x = 1 := by simp [mismatch, h]
  simp only [marked, hm, one_mul, mul_one, swap_point he hu hr v x y h]
  rw [form, swappedU, lin_add, lin_smul, unitC_lin he, lin_smul]

lemma swapped_norm (hn : 12 ≤ n) (hij : i ≠ j) (hu : ∑ l, u l = 0) (hr : u i = u j)
    (hv : dot u u + dot v v = 1) :
    let w := swappedU i u
    let b := ((n:ℝ)/2-1) • v
    ((n:ℝ)/2-2)^2 ≤ dot w w + dot b b - 2*w i*w j - (w i+w j)^2/(n-2) := by
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith
  have h₂ : 0 < (n:ℝ)-2 := by linarith
  let k := (n:ℝ)/2-2
  let r := u i
  have h₁ : swappedU i u i = (k+n-1)*r := by
    simp only [swappedU, unitC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_div_cancel_left₀ _ h₀.ne']; unfold k r; ring
  have h₃ : swappedU i u j = (k-1)*r := by
    simp only [swappedU, unitC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij.symm,
      mul_div_cancel_left₀ _ h₀.ne', ← hr]; unfold k r; ring
  have hw : dot (swappedU i u) (swappedU i u) =
      k^2*dot u u + (2*k*n+n^2-n)*r^2 := by
    rw [swappedU, dot_add_self, dot_smul_left, dot_smul_right, dot_smul_left, unitC_dot hu, unitC_sq]
    unfold k r; field_simp; ring
  have hs : ((k+n-1)*r + (k-1)*r)^2 / (n-2) ≤ 4*n*r^2 := by
    rw [div_le_iff₀ h₂]
    unfold k
    linarith [mul_nonneg (show 0 ≤ 16*(n:ℝ)-36 by linarith) (sq_nonneg r)]
  have hV : 0 ≤ (((n:ℝ)/2-1)^2 - k^2)*dot v v := by
    apply mul_nonneg _ (dot_self_nonneg v)
    unfold k; linarith
  have hg : 0 ≤ (2*k*n+n^2-n - 2*(k+n-1)*(k-1) - 4*n)*r^2 := by
    apply mul_nonneg _ (sq_nonneg _)
    unfold k; nlinarith
  dsimp only
  rw [hw, h₁, h₃, dot_smul_left,dot_smul_right]
  change k^2 ≤ _
  linarith [congrArg (fun t => k^2*t) hv]

lemma m0_lb {m : ℕ} (hm : 10 ≤ m) : 0.70 ≤ m0 m := by
  have h : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < (m:ℝ)-1 := by linarith
  have ht : 1/((m:ℝ)-1)^2 ≤ 0.02 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  exact le_sqrt_of_sq_le (by linarith)

lemma match_lower (hn : 12 ≤ n) (he : Even n) (hij : i ≠ j) (hu : ∑ l, u l = 0)
    (hr : u i = u j) (hv : dot u u + dot v v = 1) :
    0.20 ≤ E (fun x y => |form u v x y| * matchBit i j x) := by
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have hw : ∑ l, swappedU i u l = 0 := by simp [swappedU,sum_add_distrib,← mul_sum,hu,unitC_sum]
  have hh := (mismatch_lower (by omega) he hij _ _ hw (swapped_norm hn hij hu hr hv)).trans
    (swapped_bound he hij hu hr v)
  apply le_of_mul_le_mul_left _ (half_pos h₀)
  refine le_trans ?_ hh
  have h₂ : 0 ≤ (n:ℝ)/2-2 := by linarith
  have hg := m0_lb (show 10 ≤ n-2 by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg h₂)
    (show 0 ≤ (n:ℝ)/(2*(n-1)) by positivity))
  field_simp; linarith

end
end Halfspace.Y
