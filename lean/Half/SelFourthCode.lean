import Half.SelExposed

/-! # The lower bound bFourth in units of A⁴ -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ}
  {H β : ℝ} {d j low s : ℕ}

lemma bFourth_min (hd : Bounds p H β) (hj : j ≤ 84) (hs : 0 < s) (he : s = max 1 (d-j*j)) :
    (bFourth p d j low:ℝ) ≤ (H*A)^4 +
      (max ((low:ℝ)-j*(H*A)) 0)^4/(s:ℝ)^3 := by
  obtain ⟨y,hl,hu,hy⟩ := root_exists hj
  have ha := apos
  have hy' : 0 ≤ y := (by positivity : 0 ≤ (cubeRoot j:ℝ)/A).trans hl
  have h₁ := (div_le_iff₀ ha).mp hd.hlo
  have h₂ := (le_div_iff₀ ha).mp hd.hhi
  have ht := clipped_min (v := low) (by positivity : 0 ≤ (j:ℝ)) (by positivity : 0 < (s:ℝ))
    hy' (by positivity) h₁ h₂ hy
  obtain ⟨hlo,hhi⟩ := clip_bracket (p := p) (low := low) hs hl hu
  let x := lowerX p s j low (cubeRoot j)
  let xx := upperX p s j low (cubeRoot j)
  have hc (v : ℕ) : (pow4 v:ℝ) = (v:ℝ)^4 := by
    unfold pow4 sq
    push_cast
    ring
  unfold bFourth
  rw [← he]
  change ((pow4 x + pow4 (low-j*xx)/(s*s*s):ℕ):ℝ) ≤ _
  rw [Nat.cast_add,hc]
  refine le_trans ?_ ht
  refine add_le_add (pow_le_pow_left₀ (by positivity) hlo 4) ((down_le _ _).trans ?_)
  rw [hc,cast_cut,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,← pow_two,← pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hhi (by positivity))) le_rfl) 4

lemma bFourth_le (ha : Path.Normalized a H β) (hd : Bounds p H β) (hm : mass k = d)
    (i : Fin n) (hi : a i = H) (hj : vec k i = j) (hu : j ≤ 84)
    (hl : (low:ℝ)/A ≤ score a k) : (bFourth p d j low:ℝ) ≤ β^2 * A^4 := by
  let s := max 1 (d-j*j)
  have hs : 0 < s := by unfold s; omega
  have ha' := apos
  have hm' : mass k - (j:ℝ)^2 ≤ s := by
    rw [hm,pow_two]
    refine le_trans ?_ (Nat.cast_le.mpr (le_max_right _ _))
    rw [cast_cut,Nat.cast_mul]
    exact le_max_left _ _
  have he := exposed_fourth ha i hi hj (by positivity : 0 < (s:ℝ)) hm' hl
  refine (bFourth_min hd hu hs rfl).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (pow_nonneg ha'.le 4))
  rw [add_mul,mul_pow H,div_mul_eq_mul_div,← mul_pow (max _ _) (A:ℝ),max_mul_of_nonneg _ _ ha'.le,
    zero_mul,sub_mul,div_mul_cancel₀ _ ha'.ne',mul_assoc]

lemma fourth_pass (ha : Path.Normalized a H β) (hd : Bounds p H β)
    {q : ℕ} (hq : (q:ℝ) ≤ β^2 * A^4) :
    q ≤ p.B^2*AA ∧ (max p.b (Nat.sqrt (q/AA)):ℝ) ≤ β*A := by
  have h := ha.positive
  have ha' := apos
  have hu := (le_div_iff₀ ha').mp hd.bhi
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,aa_sq]
    exact hq.trans (le_trans (le_of_eq (by ring : β^2*A^4 = (β*A)^2*A^2))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg _)))
  · apply max_le ((div_le_iff₀ ha').mp hd.blo)
    apply le_of_sq_le_sq _ (by positivity)
    refine (down_root _).trans ((down_le _ _).trans ?_)
    rw [aa_sq,div_le_iff₀ (by positivity)]
    exact hq.trans_eq (by ring)

end
end Halfspace.Two.Sel.Middle
