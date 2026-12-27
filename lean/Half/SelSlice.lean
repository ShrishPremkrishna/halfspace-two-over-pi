import Half.SelMotion

/-! # A scalar rectangle test for a cluster, independent of dimension -/

namespace Halfspace.Two.Sel
open Real MeasureTheory
noncomputable section

def homeDrop (r x d : ℝ) :=
  dropCost (r^2+x^2+3.289*(max d 0)^4+8.65*(max d 0)^6)

def switchDrop (r x U : ℝ) (m : ℕ) :=
  dropCost (r^2+x^2-m*U^2)*min 1 (π*(U-1/2))^m

def MoveBound (m : ℕ) (M r R q x y v : ℝ) : Prop :=
  ∃ B U : ℝ, 0 < B ∧ B^2 ≤ m ∧ ceiling m M B R q y ≤ U ∧
    (U ≤ 1/2 ∨ switchDrop r x U m ≤ v)

def SliceBound (H r R p q x y v : ℝ) (J : ℕ) (M : ℕ → ℝ) : Prop :=
  dropCost (r^2+(max (x-2*J*H) 0)^2) ≤ v ∨
    (homeDrop r x (p-H*y) ≤ v ∧ ∀ j : ℕ, 0 < j → j ≤ J →
      MoveBound (2*j) (M (2*j)) r R q x y v)

variable {n : ℕ} {a : Fin n → ℝ} {k w : Fin n → ℤ} {z : ℝ} {A : Set ℝ}
  {T b D L H r R p q P x y v : ℝ} {J : ℕ} {M : ℕ → ℝ}

def ProjectionCap (a : Fin n → ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ w m, mass w = (m:ℕ) → |score a w| ≤ M m

lemma projection_linear (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) :
    ProjectionCap a (fun m => H*m) := by
  intro w m hm
  exact (score_le hH hu w).trans_eq (by rw [hm])

lemma MoveBound.sound {m : ℕ} {t : ℝ} (bound : MoveBound m t r R q x y v)
    (ha : dot a a = 1) (hp : 0 < product a z) (hk : nearest a z = k+w)
    (hr : 0 ≤ r) (hr₀ : r ≤ radius a k) (hr₁ : radius a k ≤ R)
    (hx : 0 ≤ x) (hx₀ : x ≤ |z-score a k|) (hx₁ : |z-score a k| ≤ y)
    (hm : 0 < mass w) (he : mass w = m) (ht : |score a w| ≤ t)
    (hq : direction a k w ≤ q) (hl : radius a k ≤ radius a (k+w)) : product a z ≤ v := by
  obtain ⟨B,U,hB,hB',hc,hs⟩ := bound
  rw [← he] at hB' hc
  have hu := (component_upper ha hm hl ht hB hB' hr₁ hq hx₁).trans hc
  obtain ⟨hp',hv⟩ := switch_bound ha hp hk hm he hu
  refine hv.trans (le_trans ?_ (hs.resolve_left hp'.not_ge))
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_min zero_le_one
    (mul_nonneg pi_pos.le (sub_nonneg.mpr hp'.le))) _)
  apply drop_anti
  have hh := pow_le_pow_left₀ hx hx₀ 2
  rw [sq_abs] at hh
  linarith only [hh, pow_le_pow_left₀ hr hr₀ 2]

lemma SliceBound.sound (bound : SliceBound H r R p q x y v J M)
    (h : Cluster a k T b D L H A) (hz : z ∈ A) (hc : Cut H (L+R) J)
    (hP : Peak a k A P) (hp : p ≤ P) (hq : P ≤ q)
    (hH : 0 ≤ H) (hu : ∀ i, |a i| ≤ H) (hd : L < D) (hl : 0 ≤ L)
    (hM : ProjectionCap a M) (hr : 0 ≤ r) (hr₀ : r ≤ radius a k) (hr₁ : radius a k ≤ R)
    (hx : 0 ≤ x) (hx₀ : x ≤ |z-score a k|) (hx₁ : |z-score a k| ≤ y) :
    product a z ≤ v := by
  have hpos := (h.piece hz).1.2
  rcases bound with hf|⟨hh,hs⟩
  · refine (h.window hH hu hd hl hr₁ hc hz).2.trans (le_trans (drop_anti ?_) hf)
    gcongr
  by_cases he : nearest a z = k
  · refine (hP.home h.unit hH hu hpos he).trans (le_trans (drop_anti ?_) hh)
    have ht : p-H*y ≤ P-H*|z-score a k| := sub_le_sub hp (mul_le_mul_of_nonneg_left hx₁ hH)
    rw [← sq_abs (z-score a k)]
    gcongr
  obtain ⟨j,hj,hm⟩ := h.mass_bound hH hu hd hl hr₁ hc hz
  have hj' : 0 < j := by
    obtain ⟨i,hi,he'⟩ := h.change hz he
    have heq : (i:ℝ) = j := by linarith
    rwa [← (show i = j by exact_mod_cast heq)]
  have hm' : mass (nearest a z-k) = ((2*j:ℕ):ℝ) := by push_cast; exact hm
  have he' : nearest a z = k+(nearest a z-k) := by abel
  refine (hs j hj' hj).sound h.unit hpos he' hr hr₀ hr₁ hx hx₀ hx₁
    (by rw [hm]; positivity) hm' (hM _ _ hm') ((hP.dom z hz).trans hq) ?_
  rw [← he']
  exact h.least z hz

end
end Halfspace.Two.Sel
