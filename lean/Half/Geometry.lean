import Half.Contact

/-! # Converting a score cap to orthogonal error and back -/
namespace Halfspace.Two

open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {r : ℝ}

/-- Stability in block units. The zero error needs no choice of a unit direction. -/
def Stable (k : Fin n → ℤ) (r : ℝ) : Prop :=
  ∀ w, dot (vec k) w = 0 → dot w w ≤ r^2 → Strict (vec k + w) → 2/π < W (vec k + w)

def error (a : Fin n → ℝ) (k : Fin n → ℤ) :=
  (mass k / dot a (vec k)) • a - vec k

lemma error_orthogonal (hp : 0 < dot a (vec k)) :
    dot (vec k) (error a k) = 0 := by
  rw [error, dot_sub_right, dot_smul_right, dot_comm (vec k) a, div_mul_cancel₀ _ hp.ne']
  exact sub_self _

lemma error_sq (ha : dot a a = 1) (hp : 0 < dot a (vec k)) :
    dot (error a k) (error a k) = mass k ^ 2 / dot a (vec k) ^ 2 - mass k := by
  rw [error, dot_sub_self, dot_smul_left, dot_smul_right, dot_smul_left, ha,
    div_mul_cancel₀ _ hp.ne', ← show mass k = dot (vec k) (vec k) from rfl, ← div_pow]
  ring

lemma cap_iff_error (ha : dot a a = 1) (hp : 0 < dot a (vec k)) :
    mass k ^ 2 ≤ dot a (vec k) ^ 2 * (mass k + r ^ 2) ↔
      dot (error a k) (error a k) ≤ r ^ 2 := by
  rw [error_sq ha hp, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < dot a (vec k) ^ 2),
    add_comm (r ^ 2), mul_comm (mass k + r ^ 2)]

lemma cap_iff_score (hd : 0 < mass k) (hp : 0 < dot a (vec k)) :
    mass k ^ 2 ≤ dot a (vec k) ^ 2 * (mass k + r ^ 2) ↔
      mass k / √(mass k + r ^ 2) ≤ dot a (vec k) := by
  rw [div_le_iff₀ (by positivity : 0 < √(mass k + r ^ 2))]
  have he : (dot a (vec k) * √(mass k + r ^ 2))^2 =
      dot a (vec k) ^ 2 * (mass k + r ^ 2) := by
    rw [mul_pow, sq_sqrt (by positivity)]
  rw [← he, sq_le_sq₀ hd.le (by positivity)]

lemma Near.win {rows : List ContactRow} (h : Near rows a k r) (ha : dot a a = 1) (hf : Strict a)
    (hs : Stable k r) : 2/π < W a := by
  have hp := div_pos h.pos h.forward
  have he : vec k + error a k = (mass k / dot a (vec k)) • a := by
    unfold error
    abel
  have hn : Strict (vec k + error a k) := by
    rw [he]
    intro x
    rw [lin_smul]
    exact mul_ne_zero hp.ne' (hf x)
  have hw := hs _ (error_orthogonal h.forward) ((cap_iff_error ha h.forward).mp h.cap) hn
  rwa [he, W_smul a hp] at hw

theorem blocks_of_stable {rows : List ContactRow} (hs : ∀ {n : ℕ} (k : Fin n → ℤ) (r : ℝ),
    0 < mass k → (∑ i, k i) % 2 = 0 → 0 ≤ r → Listed rows k r → Stable k r) :
    Blocks rows := by
  rintro n a ha hf ⟨k, r, h⟩
  exact h.win ha hf (hs k r h.pos h.parity h.nonneg h.listed)

lemma Stable.mono {s : ℝ} (h : Stable k r) (hs : 0 ≤ s) (hle : s ≤ r) :
    Stable k s := by
  intro w ho hw
  exact h w ho (hw.trans (pow_le_pow_left₀ hs hle 2))

/-- The exact radial conversion for a selection witness, before imposing
the radius. Here d - λ² is the squared distance from k to the line. -/
lemma line_sq (ha : dot a a = 1) :
    dot (vec k - dot a (vec k) • a) (vec k - dot a (vec k) • a) =
      mass k - dot a (vec k)^2 := by
  rw [dot_sub_self, dot_smul_right, dot_smul_left, dot_smul_right,
    dot_comm (vec k) a, ha, mass]
  ring

lemma error_of_line (ha : dot a a = 1) (hp : 0 < dot a (vec k)) :
    dot (error a k) (error a k) =
      (mass k - dot a (vec k)^2) * (1 + (mass k - dot a (vec k)^2) / dot a (vec k)^2) := by
  rw [error_sq ha hp]
  field_simp
  ring

end
end Halfspace.Two
