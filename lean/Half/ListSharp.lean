import Half.ListCross

/-! # A tilted comparison from separate pair and cross correlations -/
namespace Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v e u b : Fin n → ℝ}
  {N α β r t y A C U R T : ℝ}

def pairProduct (k : Fin n → ℤ) (b u : Fin n → ℝ) :=
  tied k (fun x => lin b x * lin u x) / 2

lemma Tilt.sharp (h : Tilt k v (direction k b) u (length k b) α β)
    (hl : Low k v y) (ha : A * length k b ≤ pairProduct k b b)
    (hu : -U ≤ pairProduct k b u) (hc : C ≤ cancellation k (direction k b) u)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r^2+t^2 = 1) (hle : r ≤ α)
    (hs : Limited k (direction k b) r) :
    r*A+t*(C-U) < y := by
  let z := r • direction k b + t • u
  have hz : dot (vec k) z = 0 := by
    simp [z,dot_add_right,dot_smul_right,h.e_perp,h.u_perp]
  have hv : dot z z = 1 := by
    simp only [z,dot_add_self,dot_smul_left,dot_smul_right,h.e_unit,h.u_unit,h.orth]
    linarith only [hrt]
  have hn := h.pos
  have hea : A ≤ pairProduct k b (direction k b) := by
    have he : pairProduct k b (direction k b) * length k b = pairProduct k b b := by
      unfold pairProduct
      rw [div_mul_eq_mul_div,mul_comm (tied _ _),← tied_mul]
      congr 1
      unfold tied ties
      congr 1
      apply Ex_congr
      intro x
      split
      · dsimp only; rw [direction_lin ‹_›]; field_simp
      · rfl
    exact le_of_mul_le_mul_right (ha.trans_eq he.symm) hn
  have hez : pairProduct k b z = r*pairProduct k b (direction k b) + t*pairProduct k b u := by
    have hh (x : Cube n) : lin b x * lin z x =
        r*(lin b x * lin (direction k b) x) + t*(lin b x * lin u x) := by
      rw [show z = _ from rfl,lin_add,lin_smul,lin_smul]; ring
    simp only [pairProduct,hh,tied_add,tied_mul]
    ring
  refine lt_of_le_of_lt ?_ (hl.test z hz hv (h.safe hr ht hrt hle hs))
  refine le_trans (b := pairProduct k b z + t*cancellation k (direction k b) u) ?_ ?_
  · linarith only [hez,mul_le_mul_of_nonneg_left hea hr,mul_le_mul_of_nonneg_left hu ht,
      mul_le_mul_of_nonneg_left hc ht]
  unfold pairProduct cancellation
  rw [div_eq_inv_mul,← tied_mul,← tied_mul,← tied_add]
  apply tied_mono
  intro x hx
  have ht' := hl.strict x hx
  rw [h.split,lin_add,lin_smul,lin_smul] at ht' ⊢
  have hh := Y.pair_point ht h.beta
    (Y.trial_order (hr.trans hle) ht hr h.circle hrt hle) (lin (direction k b) x) (lin u x) ht'
  rw [← sign_mul_self' (lin (direction k b) x),h.pair x hx] at hh
  have he : length k b * lin (direction k b) x = lin b x := by
    rw [direction_lin hx]; field_simp
  rw [lin_add,lin_smul,lin_smul,← he]
  linarith only [hh]

lemma Tilt.sharp_exclude (h : Tilt k v (direction k b) u (length k b) α β)
    (hl : Low k v y) (ha : A * length k b ≤ pairProduct k b b)
    (hu : -U ≤ pairProduct k b u) (hc : C ≤ cancellation k (direction k b) u)
    (hU : U ≤ C) (hr : 0 ≤ r) (hrt : r^2+t^2=1) (hRT : R^2+T^2=1) (hT : 0 ≤ T)
    (hle : r ≤ α) (hrR : r ≤ R) (hs : Limited k (direction k b) r)
    (h₁ : y ≤ r*A+t*(C-U)) (h₂ : y ≤ R*A+T*(C-U)) : False := by
  rcases lt_or_ge α R with hα|hα
  · have he := h.sharp hl ha hu hc (hr.trans hle) h.beta.le h.circle le_rfl
      (fun x hx => (hs x hx).trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)))
    exact he.not_ge (Y.arc_lower h.beta.le h.circle hrt hRT hle hα (sub_nonneg.mpr hU) h₁ h₂)
  exact (h.sharp hl ha hu hc (hr.trans hrR) hT hRT hα
    (fun x hx => (hs x hx).trans (mul_le_mul_of_nonneg_right hrR (abs_nonneg _)))).not_ge h₂

end
end Halfspace.Two.Test
