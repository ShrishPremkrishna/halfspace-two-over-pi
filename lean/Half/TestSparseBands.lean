import Half.TestSparseSlice

/-! # Covering all splits of the unit perturbation -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {s : SparseSpec}
  {x y z w r A : ℤ}

def splitNorm (S : Finset (Fin n)) (v : Fin n → ℝ) (z : ℝ) :=
  √(∑ i ∈ S, (z*v i)^2)

lemma split_identity (S : Finset (Fin n)) (z : ℝ) (hv : dot v v = 1) :
    splitNorm S v z ^ 2 + ∑ i ∈ Sᶜ, (z*v i)^2 = z^2 := by
  rw [splitNorm,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),sum_add_sum_compl]
  simp only [mul_pow,← mul_sum,← dot_self_eq,hv,mul_one]

abbrev SplitRow := ℤ × ℤ × List SliceRow

def splitCheck (s : SparseSpec) (z y A : ℤ) : List SplitRow → ℤ → Bool
  | [], x => decide (y ≤ x)
  | (w,r,l)::b, x => decide (0 ≤ x ∧ x ≤ w ∧ 0 ≤ r ∧ z^2 ≤ x^2+r^2) &&
    sliceCheck s w r l 0 (2000000000000000000*A) && splitCheck s z y A b w

def Bands (s : SparseSpec) (z x y A : ℤ) : Prop :=
  ∀ {m : ℕ} {k : Fin m → ℤ} (p : s.Selection k) {v : Fin m → ℝ}, 308 ≤ mass k →
    dot v v = 1 → micro x ≤ splitNorm p.S v (micro z) →
    splitNorm p.S v (micro z) < micro y →
    backArea k (edgeWave k v (micro z)) 0 4.5 ≤ micro A

lemma bands_checked (l : List SplitRow) (ha : 0 ≤ s.a) (hc : 0 ≤ s.c)
    (hh : splitCheck s z y A l x = true) : Bands s z x y A := by
  intro m k p v hd hv
  induction l generalizing x with
  | nil =>
    intro h₁ h₂
    exact False.elim (not_lt.mpr ((micro_le (of_decide_eq_true hh)).trans h₁) h₂)
  | cons b l ih =>
    obtain ⟨w,r,t⟩ := b
    obtain ⟨h₀,ht⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨h₁,hs⟩ := Bool.and_eq_true_iff.mp h₀
    obtain ⟨hx,hw,hr,hz⟩ := of_decide_eq_true h₁
    intro hl hu
    rcases le_total (micro w) (splitNorm p.S v (micro z)) with ho|ho
    · exact ih ht ho hu
    have he : (micro z)^2 ≤ (micro x)^2+(micro r)^2 := by
      have hn : (z:ℝ)^2 ≤ (x:ℝ)^2+(r:ℝ)^2 := by exact_mod_cast hz
      unfold micro
      linarith only [hn]
    have hi : SliceInput p v (micro z) w r := by
      have : 0 ≤ w := hx.trans hw
      refine ⟨hd,by unfold micro; positivity,by unfold micro; positivity,
        by unfold micro; positivity,by unfold micro; positivity,?_,?_⟩
      · exact (sqrt_le_iff.mp ho).2
      linarith only [he,split_identity p.S (micro z) hv,
        pow_le_pow_left₀ (by unfold micro; positivity) hl 2]
    have h := hi.sum t hs
    rw [show micro 0 = 0 by norm_num [micro]] at h
    refine h.trans_eq ?_
    unfold fineUnit micro
    push_cast
    ring

lemma Bands.add {u : ℤ} (h : Bands s z x u A) (g : Bands s z u y A) :
    Bands s z x y A := by
  intro m k p v hd hv hl hu
  rcases lt_or_ge (splitNorm p.S v (micro z)) (micro u) with hm|hm
  · exact h p hd hv hl hm
  exact g p hd hv hm hu

lemma Bands.full (h : Bands s z 0 (z+1) A) (p : s.Selection k) (hd : 308 ≤ mass k)
    (hz : 0 ≤ z) (hv : dot v v = 1) :
    backArea k (edgeWave k v (micro z)) 0 4.5 ≤ micro A := by
  refine h p hd hv (by rw [show micro 0 = 0 by norm_num [micro]]; exact sqrt_nonneg _) ?_
  have hm : splitNorm p.S v (micro z) ≤ micro z := by
    apply le_of_sq_le_sq _ (by unfold micro; positivity)
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
      (split_identity p.S (micro z) hv)
  exact hm.trans_lt (by unfold micro; push_cast; linarith)

end
end Halfspace.Two.Test
