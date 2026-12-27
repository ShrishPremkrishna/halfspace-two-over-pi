import Half.Contact
import Half.Affine
import Half.Szarek

/-! # Joining selection and stability, with a movable meeting point -/
namespace Halfspace.Two

open Real Finset
variable {n : ℕ} {a : Fin n → ℝ} {H L : ℝ} {rows : List ContactRow}

theorem selection_eight_tenths : Large rows 0.8 := by
  rintro n a _ ⟨i, hi⟩ h
  have hκ : √(2 / π) ≤ 0.8 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d4])⟩
  exact False.elim (h.not_ge (hκ.trans (hi.trans (abs_le_first a i))))

lemma Small.lower {H' : ℝ} (S : Small rows H) (hle : H' ≤ H) : Small rows H' := by
  intro n a ha hh
  exact S a ha (fun i => (hh i).trans hle)

lemma Large.raise {L' : ℝ} (T : Large rows L) (hle : L ≤ L') : Large rows L' := by
  rintro n a ha ⟨i, hi⟩
  exact T a ha ⟨i, hle.trans hi⟩

lemma middle_of_overlap (h : L ≤ H) : Middle rows H L := by
  rintro n a _ ⟨i, hi⟩ hmax
  exact False.elim ((hi.trans (hmax i)).not_ge h)

theorem selected_weight (B : Blocks rows) (ha : dot a a = 1) (hf : Strict a)
    (hs : Selects rows a) : 2 / π ≤ W a := by
  rcases lt_or_ge (F a) (√(2 / π)) with h | h
  · exact (B a ha hf (hs h)).le
  · have hsq := pow_le_pow_left₀ (sqrt_nonneg _) h 2
    rw [sq_sqrt (by positivity : 0 ≤ 2 / π)] at hsq
    exact hsq.trans (W_ge_abs a ((dot_self_eq a).symm.trans ha))

theorem ends (B : Blocks rows) (S : Small rows H) (T : Large rows L) (ha : dot a a = 1)
    (hf : Strict a) (he : (∀ i, |a i| ≤ H) ∨ (∃ i, L ≤ |a i|)) :
    2 / π ≤ W a :=
  selected_weight B ha hf (he.elim (S a ha) (T a ha))

theorem homogeneous (B : Blocks rows) (S : Small rows H) (T : Large rows L) (M : Middle rows H L)
    (v : Fin n → ℝ) (hf : Strict v) : 2 / π ≤ W v := by
  have hv : v ≠ 0 := by
    intro hz
    have h := hf (fun _ => true)
    simp [hz, lin] at h
  have hu := hat_self hv
  have hp := inv_pos.mpr (hat_pos hv)
  have hn : Strict (hat v) := by
    intro x
    rw [hat, lin_smul]
    exact mul_ne_zero hp.ne' (hf x)
  rw [← W_smul v hp]
  apply selected_weight B hu hn
  by_cases h : ∀ i, |hat v i| ≤ H
  · exact S _ hu h
  by_cases l : ∃ i, L ≤ |hat v i|
  · exact T _ hu l
  push Not at h l
  exact M _ hu h l

/-- Homogenizing a strict affine form accounts for either value of the
new sign. The coefficient of the new sign is the shifted threshold. -/
lemma strict_cons {t : ℝ} (ht : ∀ x, lin a x ≠ t) :
    Strict (Fin.cons (-t) a : Fin (n+1) → ℝ) := by
  intro x
  rw [Y.prepend]
  cases x 0
  · have hh := ht (neg (Fin.tail x))
    rw [lin_neg] at hh
    simp only [sg, Bool.false_eq_true, ite_false]
    intro hx
    apply hh
    linarith
  · have hh := ht (Fin.tail x)
    simp only [sg, ite_true]
    intro hx
    apply hh
    linarith

theorem affine (H L : ℝ) (B : Blocks rows) (S : Small rows H) (T : Large rows L)
    (M : Middle rows H L) (n : ℕ) (a : Fin n → ℝ) (s b : ℝ)
    (hb : b = 1 ∨ b = -1) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := by
  intro f
  obtain ⟨t, ht, he⟩ := Y.remove_ties a s b hb
  have hf : f = fun x => Real.sign (lin a x - t) := funext he
  rw [hf, ← W_cons]
  exact homogeneous B S T M _ (strict_cons ht)

theorem affine_of_overlap (B : Blocks rows) (S : Small rows H) (T : Large rows L) (h : L ≤ H)
    (n : ℕ) (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    let f : Cube n → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π ≤ (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 :=
  affine H L B S T (middle_of_overlap h) n a s b hb

end Halfspace.Two
