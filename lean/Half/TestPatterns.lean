import Half.TestEntries

/-! # Five equality patterns suffice for the coefficient test -/
namespace Halfspace.Two.Test
noncomputable section
variable {n : ℕ}

private lemma sym12 (P : Four n) (i j k l : Fin n) :
    sym P i j k l = sym P j i k l := by
  simp only [sym, rev₁, rev₂, rev₃, transpose, Pi.add_apply]
  abel

private lemma sym23 (P : Four n) (i j k l : Fin n) :
    sym P i j k l = sym P i k j l := by
  simp only [sym, rev₁, rev₂, rev₃, transpose, Pi.add_apply]
  abel

private lemma sym34 (P : Four n) (i j k l : Fin n) :
    sym P i j k l = sym P i j l k := by
  simp only [sym, rev₁, rev₂, rev₃, transpose, Pi.add_apply]
  abel

theorem sym_cases {P Q : Four n}
    (h4 : ∀ i, sym P i i i i = sym Q i i i i)
    (h31 : ∀ i j, i ≠ j → sym P i i i j = sym Q i i i j)
    (h22 : ∀ i j, i ≠ j → sym P i i j j = sym Q i i j j)
    (h211 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → sym P i i j k = sym Q i i j k)
    (h1 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      sym P i j k l = sym Q i j k l) : sym P = sym Q := by
  have h (i j k : Fin n) : sym P i i j k = sym Q i i j k := by
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k
      · subst k; exact h4 i
      exact h31 i k hik
    by_cases hik : i = k
    · subst k; rw [sym34 P, sym34 Q]; exact h31 i j hij
    by_cases hjk : j = k
    · subst k; exact h22 i j hij
    exact h211 i j k hij hik hjk
  have h' (i j k l : Fin n) (hij : i = j ∨ i = k ∨ j = k) :
      sym P i j k l = sym Q i j k l := by
    rcases hij with rfl|rfl|rfl
    · exact h ..
    · rw [sym23 P, sym23 Q]; exact h ..
    · rw [sym12 P, sym12 Q, sym23 P, sym23 Q]; exact h ..
  funext i j k l
  by_cases h₁ : i = j ∨ i = k ∨ j = k
  · exact h' _ _ _ _ h₁
  by_cases h₂ : i = l ∨ j = l
  · rw [sym34 P, sym34 Q]; exact h' _ _ _ _ (.inr h₂)
  by_cases h₃ : k = l
  · rw [sym23 P, sym23 Q, sym34 P, sym34 Q]; exact h' _ _ _ _ (.inr (.inr h₃))
  apply h1 <;> grind

lemma sym_pairs (P : Four n) (hs : ∀ i j k l, P i j k l = P k l i j)
    (hr : ∀ i j k l, P i j k l = P j i k l) (i j k l : Fin n) :
    sym P i j k l = 8*(P i j k l + P i k j l + P i l j k) := by
  have hr' (a b c d : Fin n) : P a b c d = P a b d c := by
    rw [hs, hr, hs]
  have h (a b c d : Fin n) :
      (P a b c d + P b a c d + (P a b d c + P b a d c)) = 4 * P a b c d := by
    rw [hr b a, hr b a, hr' a b d c]
    ring
  simp only [sym, rev₁, rev₂, rev₃, transpose, Pi.add_apply, h]
  rw [
    hs k l i j, hs j l i k, hs j k i l]
  ring

variable {w : Fin n → ℕ} {g : Groups} {p : Plan}
lemma sym_matrix (hw : Matches w g) (hv : Valid w g p) (f : Cubic) (z : ℝ)
    (i j k l : Fin n) :
    sym (gramReal (matrix w g p f) z) i j k l =
      8*((matrix w g p f i j k l : ℝ)/z + (matrix w g p f i k j l : ℝ)/z +
        (matrix w g p f i l j k : ℝ)/z) := by
  apply sym_pairs
  · intro a b c d; unfold gramReal; rw [matrix_swap hw hv]
  · intro a b c d; unfold gramReal; rw [matrix_rev hw hv]


lemma cov_swap (k : Fin n → ℤ) (i j : Fin n) : cov k i j = cov k j i := by
  simp only [cov, mul_comm]

lemma cov_self {k : Fin n → ℤ} (hp : 0 < prob k) (i : Fin n) : cov k i i = 1 := by
  simp only [cov, sg_mul_self, cond]
  exact div_self hp.ne'

lemma joint_pair (k : Fin n → ℤ) (i j l : Fin n) : joint k i i j l = cov k j l := by
  simp [joint, sg_mul_self, cov]

private lemma joint12 (k : Fin n → ℤ) (i j l s : Fin n) :
    joint k i j l s = joint k j i l s := by simp only [joint, mul_comm]

private lemma joint23 (k : Fin n → ℤ) (i j l s : Fin n) :
    joint k i j l s = joint k i l j s := by simp only [joint, mul_assoc, mul_left_comm]

private lemma joint34 (k : Fin n → ℤ) (i j l s : Fin n) :
    joint k i j l s = joint k i j s l := by simp only [joint, mul_comm]

private lemma delta_swap (i j : Fin n) : idMat n i j = idMat n j i := by
  simp [idMat, eq_comm]

def entry (k : Fin n → ℤ) (g u h L : ℝ) (i j : Fin n) :=
  3*L*h^2*cov k i j - (g+u)*idMat n i j

private lemma entry_swap (k : Fin n → ℤ) (g u h L : ℝ) (i j : Fin n) :
    entry k g u h L i j = entry k g u h L j i := by
  rw [entry, entry, cov_swap, delta_swap]

set_option maxHeartbeats 800000 in
lemma sym_rhs (k : Fin n → ℤ) (g u h L : ℝ) (R : Three n)
    (hr : ∀ a b c, R a b c = R b a c) (hs : ∀ a b c, R a b c = R a c b)
    (i j l s : Fin n) :
    sym (directTensor k (g+u/2) u h L 0 + shift (vec k) R) i j l s =
      4*(entry k g u h L i j * idMat n l s + entry k g u h L l s * idMat n i j +
        entry k g u h L i l * idMat n j s + entry k g u h L j s * idMat n i l +
        entry k g u h L i s * idMat n j l + entry k g u h L j l * idMat n i s) -
      24*L*joint k i j l s +
      6*(vec k i*R j l s + vec k j*R i l s + vec k l*R i j s + vec k s*R i j l) := by
  have hm : directMatrix k (g+u/2) u h L 0 = entry k g u h L := by
    funext a b
    simp only [directMatrix, entry, Pi.zero_apply, zero_mul, zero_div, sub_zero]
    ring
  simp only [sym, rev₁, rev₂, rev₃, transpose, Pi.add_apply, directTensor, hm, shift,
    hr, hs, entry_swap, delta_swap, joint12, joint23, joint34]
  ring

end
end Halfspace.Two.Test
