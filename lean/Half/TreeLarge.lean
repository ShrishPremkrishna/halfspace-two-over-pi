import Half.TreeBand

/-! # Listed and unprotected large shells -/
namespace Halfspace.Two.Trees
open Real Finset
noncomputable section

variable {n j t L : ℕ} {a : Fin n → ℝ} {v : Fin n → ℤ} {s : Band} {xs : Box}

lemma far_shell (ha : Bad a) (hj : j ≤ 100) (hd : 484 ≤ mass v) :
    4 ≤ (z j)^2 + mass v - 2*z j*dot a (vec v) := by
  have hz : z j ≤ 20 := by unfold z; have : (j:ℝ) ≤ 100 := (by exact_mod_cast hj); linarith
  have h₀ := z_nn j
  have hq := Sel.score_sq ha.unit v
  unfold Sel.score at hq
  rcases le_total (dot a (vec v)) 22 with h|h
  · nlinarith only [hd,mul_le_mul_of_nonneg_left h h₀,hz,sq_nonneg (z j-20)]
  · nlinarith only [hq,hz,h,sq_nonneg (dot a (vec v)-z j-2)]

lemma listed_eval (ha : Bad a) (hj : j ≤ 100) (hc : checkBand j s = true)
    (hd : 0 < mass v) (hp : (∑ i, v i)%2 = 0) (hl : Listed upperContacts v 0.70)
    (hL : L ≤ s.1.1) (hS : mass v ≤ 40 → L ≤ s.2) :
    (L:ℝ)/(↑(Q*25:ℕ)) ≤ (z j)^2 + mass v - 2*z j*dot a (vec v) := by
  rw [checkBand,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_total 484 (mass v) with h|h
  · refine le_trans ?_ (far_shell ha hj h)
    have ht : (L:ℝ) ≤ 100*(Q:ℝ) := by exact_mod_cast hL.trans hc.1.1.2
    rw [div_le_iff₀ (by norm_num [Q] : (0:ℝ) < ↑(Q*25:ℕ)),Nat.cast_mul]
    push_cast; linarith only [ht]
  obtain ⟨p,hp'⟩ := Sel.mass_even hp
  have h₁ : 0 < p := by exact_mod_cast (show (0:ℝ) < p by linarith)
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁.ne'
  have h₂ : p < 242 := by
    have hcast : (p:ℝ) < 242 := by push_cast at hp'; linarith
    exact_mod_cast hcast
  have hh := every_ok (f := checkMass j s) (s := 242) hc.2 h₂
  simp only [checkMass,decide_eq_true_eq] at hh
  have hm : mass v = ((2*(p+1):ℕ):ℝ) := by rw [hp']; push_cast; rfl
  have hh' : L ≤ gap j (2*(p+1)) (cap (2*(p+1)) 700) := by
    refine le_trans ?_ hh
    split
    · apply hS; rw [hm]; exact_mod_cast (by assumption : 2*(p+1) ≤ 40)
    · exact hL
  have hl' : Listed upperContacts v (((700:ℕ):ℝ) / 1000) := by
    norm_num at hl ⊢; exact hl
  have hs := ha.score_lt hm (by omega) hp hl' (cap_ok (by omega) 700)
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hh') (by positivity))
    (gap_bound ha hm hs.le j)

/-- Numerator with denominator m², where m = 5Q. -/
def normGap (j d : ℕ) := (j*Q - 5*(Nat.sqrt (d*Q^2)+1))^2

lemma norm_bound {d : ℕ} (ha : Bad a) (hd : mass v ≤ d) (j : ℕ) :
    (normGap j d:ℝ)/(↑(m^2:ℕ)) ≤ (z j)^2 + mass v - 2*z j*dot a (vec v) := by
  have hq := Sel.score_sq ha.unit v
  unfold Sel.score at hq
  have h : dot a (vec v) ≤ coord (Nat.sqrt (d*Q^2)+1) := by
    have hh : (d:ℝ) * Q^2 < ((Nat.sqrt (d*Q^2)+1:ℕ):ℝ)^2 := by
      exact_mod_cast Nat.lt_succ_sqrt' (d*Q^2)
    apply le_of_sq_le_sq _ (coord_nn _)
    rw [coord,div_pow,le_div_iff₀ (by have := Qpos; positivity)]
    exact (mul_le_mul_of_nonneg_right (hq.trans hd) (sq_nonneg _)).trans hh.le
  refine le_trans ?_ (show (z j-dot a (vec v))^2 ≤ _ by linarith only [hq])
  unfold normGap
  rcases le_total (5*(Nat.sqrt (d*Q^2)+1)) (j*Q) with hl|hl
  · rw [Nat.cast_pow,Nat.cast_pow,← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_sub hl]
    refine le_trans ?_ (sub_le_sub_left h _)
    unfold coord z m
    push_cast
    have := Qpos
    exact le_of_eq (by field_simp)
  · rw [Nat.sub_eq_zero_of_le hl]; simp [sq_nonneg]

end
end Halfspace.Two.Trees
