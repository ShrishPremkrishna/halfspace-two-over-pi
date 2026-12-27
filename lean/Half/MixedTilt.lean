import Half.Contrast

/-! # Group-mean tilt for two even counts -/
namespace Halfspace.Two.Tilt
open Real Finset G Y
noncomputable section
variable {h m q : ℕ} {g : ℝ}

lemma choose_sign (hg : 0 < g) (V : Fin (h+m+q) → ℝ) :
    ∃ s : ℝ, |s| = g ∧ 0 ≤ dot V (contrast h m q s) := by
  rcases le_total 0 (dot V (contrast h m q g)) with he|he
  · exact ⟨g,abs_of_pos hg,he⟩
  refine ⟨-g,by rw [abs_neg,abs_of_pos hg],?_⟩
  rw [dot_comm,contrast_dot] at he ⊢
  simp only [neg_neg,neg_mul,neg_div] at he ⊢
  linarith only [he]

lemma centered_of_perp {s : ℝ} (hs : s ≠ 0) {T : Fin (h+m+q) → ℝ}
    (hh : 0 < h) (ht : dot (mixed h m q) T = 0) (hc : dot (contrast h m q s) T = 0) :
    ∑ i, front h (front (h+m) T) i = 0 ∧ ∑ i, back h (front (h+m) T) i = 0 := by
  rw [dot_mixed] at ht
  rw [contrast_dot] at hc
  set a := ∑ i, front h (front (h+m) T) i
  set b := ∑ i, back h (front (h+m) T) i
  have hb : b = -2*a := by linarith
  rw [hb] at hc
  have ha : a = 0 := by
    apply mul_left_cancel₀ hs
    rw [mul_zero]
    have hx : s*m/(4*h+m : ℝ)*a + -s*2*h/(4*h+m : ℝ)*(-2*a) = s*a := by
      field_simp; ring
    exact hx.symm.trans hc
  exact ⟨ha, by linarith⟩

def CommonBound (h m : ℕ) (B : ℝ) : Prop :=
  ∀ {q : ℕ} (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ), (∑ i, v i) = 0 →
    (∑ i, u i) = 0 → dot v v+dot u u+dot b b = 1 → B ≤ common v u b

theorem mixed_tilt {r : ℝ} (hh : 0 < h) (he : Even h) (hm : Even m)
    (hg : 0 < g) (hg' : g^2*h*m = 4*h+m)
    {μ Y A B l b : ℝ} (hr : r ≤ μ)
    (hs : √((4*h+m+μ^2)*(2/π)) < twoMean h m + μ*Y)
    (hl : ∀ (x : Cube h) (y : Cube m), value x y ≠ 0 →
      r*(g * |total x-2*h/(4*h+m:ℝ)*value x y|) ≤ 0.85*|value x y|)
    (hA : A ≤ g*(tieFirst h m - |offMean h m-2*h*twoMean h m/(4*h+m : ℝ)|))
    (hB : CommonBound h m B)
    (hb : 0 ≤ B) (hu : l^2+b^2 = 1) (h1 : Y ≤ l*A+b*B)
    (h2 : Y ≤ 0.85*A+0.5267*B)
    (hsmall : ∀ {q : ℕ} (V : Fin (h+m+q) → ℝ) (s : ℝ), |s| = g → dot V V = 1 →
      dot (mixed h m q) V = 0 → 0 ≤ dot V (contrast h m q s) →
      dot V (contrast h m q s) < l → Y ≤ G.slope (mixed h m q) V) : MixedAt h m r := by
  intro q V δ hv ho hd hd' hf
  obtain ⟨s,hsg,ha⟩ := choose_sign (h := h) (m := m) (q := q) hg V
  have hne : s ≠ 0 := abs_pos.mp (hsg.symm ▸ hg)
  have hsn : s^2*h*m = 4*h+m := by rw [← sq_abs,hsg,hg']
  have htest : √((dot (mixed h m q) (mixed h m q)+μ^2)*(2/π)) < F (mixed h m q)+μ*Y := by
    rw [mixed_norm,F,mixed_mean]
    push_cast
    exact hs
  apply oriented hd hd' hr hf htest hv ho (contrast_unit hh hsn) contrast_perp ha
    (common_zero hh he hm) _ _ _ hb hu h1 h2 (hsmall V s hsg hv ho ha)
  · intro z
    obtain ⟨⟨w,b'⟩,rfl⟩ := (Halfspace.Y.join (finSumFinEquiv : Fin (h+m) ⊕ Fin q ≃ _)).surjective z
    obtain ⟨⟨x,y⟩,rfl⟩ := (Halfspace.Y.join (finSumFinEquiv : Fin h ⊕ Fin m ≃ _)).surjective w
    change lin (mixed h m q) (triple x y b') ≠ 0 →
      _ * |lin (contrast h m q s) (triple x y b')| ≤ _ * |lin (mixed h m q) (triple x y b')|
    rw [lin_mixed,contrast_lin hh,abs_mul,hsg]
    exact hl x y
  · rw [contrast_slope hh,hsg]
    apply hA.trans
    have hneg := neg_le_abs (s*(offMean h m-2*h*twoMean h m/(4*h+m : ℝ)))
    rw [abs_mul,hsg] at hneg
    linarith only [hneg]
  · intro T hn ht hc
    obtain ⟨h1,h2⟩ := centered_of_perp hne hh ht hc
    rw [remainder_eq hh hne T h1 h2]
    rw [dot_split,dot_split (k := h)] at hn
    exact hB _ _ _ h1 h2 hn

end
end Halfspace.Two.Tilt
