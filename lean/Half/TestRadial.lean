import Half.Switch

/-! # Support on the ties of an arbitrary integer block

The off-tie drift is signed. On the tie set we charge the full absolute
moment, including the coordinates of weight zero. No parity assumption
is needed for the reduction. -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {r t Y : ℝ}

def ties (k : Fin n → ℤ) (f : Cube n → ℝ) : ℝ :=
  Ex fun x => if lin (vec k) x = 0 then f x else 0

def prob (k : Fin n → ℤ) : ℝ := ties k fun _ => 1
def cond (k : Fin n → ℤ) (f : Cube n → ℝ) : ℝ := ties k f / prob k
def drift (k : Fin n → ℤ) (v : Fin n → ℝ) : ℝ :=
  Ex fun x => Real.sign (lin (vec k) x) * lin v x

lemma prob_zero (h : Strict (vec k)) : prob k = 0 := by
  unfold Strict at h
  simp [prob, ties, h]

lemma prob_nonneg (k : Fin n → ℤ) : 0 ≤ prob k :=
  Ex_nonneg fun x => by split <;> norm_num

lemma cond_mono {f g : Cube n → ℝ} (h : ∀ x, lin (vec k) x = 0 → f x ≤ g x) :
    cond k f ≤ cond k g := by
  apply div_le_div_of_nonneg_right _ (prob_nonneg k)
  apply Ex_mono
  intro x
  split_ifs with hx
  · exact h x hx
  · exact le_rfl

lemma cond_sub (k : Fin n → ℤ) (f g : Cube n → ℝ) :
    cond k (fun x => f x - g x) = cond k f - cond k g := by
  unfold cond ties
  rw [← sub_div, ← Ex_sub]
  congr 1
  apply Ex_congr
  intro x
  split <;> simp

lemma cond_mul (k : Fin n → ℤ) (c : ℝ) (f : Cube n → ℝ) :
    cond k (fun x => c * f x) = c * cond k f := by
  unfold cond ties
  rw [← mul_div_assoc, ← Ex_mul_left]
  congr 1
  apply Ex_congr
  intro x
  split <;> simp

lemma support_self (k : Fin n → ℤ) (v : Fin n → ℝ) :
    support (vec k) v v = drift k v + ties k (fun x => |lin v x|) := by
  simp only [support, drift, ties, sign_mul_self']

/-- The zero perturbation can only occur for a strict block. -/
lemma at_center (hd : 0 < mass k)
    (hs : √(mass k * (2/π)) < F (vec k)) : 2/π < W (vec k) := by
  have h := G.test_le (vec k) (vec k)
  simp only [sign_mul_self'] at h
  by_contra! hw
  exact hs.not_ge (h.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw hd.le)))

/-- A uniform lower bound on the signed support suffices. The separate
center condition allows the same reduction for tie-free blocks. -/
theorem radial (hd : 0 < mass k) (hr : 0 ≤ r) (ht : r ≤ t)
    (hc : Strict (vec k) → Y ≤ 0)
    (hs : √((mass k + t^2) * (2/π)) < F (vec k) + t * Y)
    (hy : ∀ v, dot (vec k) v = 0 → dot v v = 1 →
      Y ≤ drift k v + ties k (fun x => |lin v x|)) : Stable k r := by
  intro w ho hw hf
  have ht0 := hr.trans ht
  by_cases h : w = 0
  · rw [h, add_zero] at hf ⊢
    apply at_center hd
    have hh : √(mass k * (2/π)) ≤ √((mass k + t^2) * (2/π)) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg t))
        (by positivity))
    exact (hh.trans_lt hs).trans_le (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos ht0 (hc hf)))
  have hδ := hat_pos h
  have hδr := (sqrt_le_iff).mpr ⟨hr, hw⟩
  have he : √(dot w w) • hat w = w := by
    rw [hat, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  have horth : dot (vec k) (hat w) = 0 := by rw [hat, dot_smul_right, ho, mul_zero]
  have htest := switch_test hδ hδr ht (by rwa [he]) (safe_self r (vec k) (hat w))
    horth (hat_self h)
  rw [he, support_self] at htest
  by_contra! hbad
  have hmul := mul_le_mul_of_nonneg_left (hy _ horth (hat_self h)) ht0
  exact hs.not_ge ((add_le_add le_rfl hmul).trans (htest.trans
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ mass k + t^2 by positivity)))))

/-- A drift estimate alone covers the case without ties. -/
theorem of_drift (hd : 0 < mass k) (hr : 0 ≤ r) (ht : r ≤ t) (hy : Y ≤ 0)
    (hs : √((mass k + t^2) * (2/π)) < F (vec k) + t * Y)
    (hb : ∀ v, dot (vec k) v = 0 → dot v v = 1 → Y ≤ drift k v) : Stable k r := by
  apply radial hd hr ht (fun _ => hy) hs
  intro v ho hu
  exact (hb v ho hu).trans (le_add_of_nonneg_right
    (Ex_nonneg fun x => by split <;> positivity))

end
end Halfspace.Two.Test
