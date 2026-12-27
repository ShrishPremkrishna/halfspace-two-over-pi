import Half.YbProject

/-! # Pair moments and cancellation with one free bit -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a c : Fin n → ℝ} {b d : Fin q → ℝ} {L A B : ℝ}

lemma form_mixed (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ) (c : Fin n → ℝ) (d : Fin q → ℝ) :
    E (fun x y => form a b x y * form c d x y) = n * dot a c / (n-1) + dot b d := by
  rw [E_sm]
  simp only [form, add_mul, mul_add, Ex_add, Ex_mul_left, Ex_mul_right, Ex_const,
    free_zero, mul_zero, zero_mul, add_zero, zero_add, Ex_lin_mul, sm_add, sm_const, slice_bilin he ha]

lemma pair_data (he : Even n) (hl : 0 < L) (hc : ∑ i, c i = 0) (hn : dot c c + dot d d = L^2)
    (hL : L^2 ≤ 2) (hp : ∀ x y, form c d x y = 0 ∨ form c d x y = 2 ∨ form c d x y = -2)
    (ha : L*A ≤ (n * dot c c / (n-1) + dot d d)/2)
    (hb : ∀ u : Fin n → ℝ, ∀ v : Fin q → ℝ, ∑ i, u i = 0 → dot u u + dot v v = 1 →
      dot u c + dot v d = 0 →
      B ≤ dot u c / (2*(n-1)) + E (fun x y => |form u v x y| * (if form c d x y = 0 then 1 else 0))) :
    PairData c d L A B := by
  refine ⟨hl,hc,hn,hL,hp,?_,fun u v hu hv ho => ?_⟩
  · have hh (x y) : |form c d x y| = form c d x y ^ 2 / 2 := by
      rcases hp x y with h | h | h <;> rw [h] <;> norm_num
    rw [E_congr hh, E_div, form_second he hc]
    exact ha
  · have hh (x y) : Real.sign (form c d x y) * form u v x y = (form u v x y * form c d x y)/2 := by
      rw [sign_pair (hp x y)]; ring
    rw [E_add, E_congr hh, E_div, form_mixed he hu]
    refine (hb u v hu hv ho).trans (le_of_eq ?_)
    have h₁ : (n:ℝ) ≠ 1 := by
      have ht : n ≠ 1 := by obtain ⟨r,hr⟩ := he; omega
      exact_mod_cast ht
    rw [show dot v d = -dot u c by linarith]; field_simp; ring

lemma sign_options (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

lemma pair_cancel (i : Fin q) {T Z : TestFn n q}
    (hp : ∀ x y, (form c d x y = 0 ↔ form c d x (fl i y) ≠ 0))
    (hz : ∀ x y, Z x (fl i y) = Z x y)
    (he : ∀ x y, form c d x y = 0 → T x y = Z x y) :
    E (fun x y => |T x y| * (if form c d x y = 0 then 1 else 0)) =
      E (fun x y => |Z x y|)/2 := by
  let H := fun x y => |T x y| * (if form c d x y = 0 then (1:ℝ) else 0)
  have hh (x y) : H x y + H x (fl i y) = |Z x y| := by
    have h := hp x y
    by_cases h₁ : form c d x y = 0
    · simp [H, h₁, he x y h₁, h.mp h₁]
    have h₂ : form c d x (fl i y) = 0 := by by_contra hn; exact h₁ (h.mpr hn)
    simp [H, h₁,h₂, he x _ h₂, hz]
  have ht := E_congr hh
  rw [E_add, E_free_equiv] at ht
  change E H = _
  linarith

lemma m0_half (hn : 4 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (hb : 1 ≤ dot a a + dot b b) :
    m0 n / 2 ≤ E (fun x y => |form a b x y|)/2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (le_mul_of_one_le_right (sqrt_nonneg _) (le_sqrt_of_sq_le (by simpa using hb))).trans (form_lower hn he ha b)

lemma pick_sign (x : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ x*s = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg h]⟩
  · exact ⟨-1, Or.inr rfl, by simp [abs_of_nonpos h]⟩

lemma dot_at (a : Fin n → ℝ) (i : Fin n) (s : ℝ) : dot a (Pi.single i s) = a i*s := by
  simp [dot, Pi.single_apply]

lemma lin_at (x : Cube n) (i : Fin n) (s : ℝ) : lin (Pi.single i s) x = s * sg (x i) := by
  simp [lin, Pi.single_apply]

lemma erase_sq (v : Fin n → ℝ) (j : Fin n) :
    dot (v - Pi.single j (v j)) (v - Pi.single j (v j)) = dot v v - v j ^ 2 := by
  rw [dot_sub_self, dot_at, dot_at, Pi.single_eq_same]; ring

end
end Halfspace.Y
