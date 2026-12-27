import Half.LoneTest

/-! # Sample the tie slice with one positive heavy sign

The last two positions have sign -1. Pair the other positions across
two halves. Only the sign of the heavy coefficient is reversed in c,
so the shift in the free-sign expectation is minus the marked sum. -/
namespace Halfspace.Two.Lone
open Finset Real Y.Matching G
noncomputable section
variable {r s : ℕ}

def layout (r : ℕ) : Marked (r+r+2) r where
  i := Fin.natAdd (r+r) (0 : Fin 2)
  j := Fin.natAdd (r+r) (1 : Fin 2)
  u k := Fin.castAdd 2 (Fin.castAdd r k)
  v k := Fin.castAdd 2 (Fin.natAdd r k)
  ij := by simp
  ui := by intro k h; have := congrArg Fin.val h; simp at this; omega
  uj := by intro k h; have := congrArg Fin.val h; simp at this; omega
  vi := by intro k h; have := congrArg Fin.val h; simp at this; omega
  vj := by intro k h; have := congrArg Fin.val h; simp at this; omega
  uv := by intro k l h; have := congrArg Fin.val h; simp at this; omega
  left := by intro k l h; simpa using h
  right := by intro k l h; simpa using h

def row (r : ℕ) (a : Fin (r+r+2) → ℝ) (c : ℝ) (σ : Perm (r+r+2)) :=
  c + a (σ (layout r).i) + a (σ (layout r).j)

def support (r : ℕ) (a : Fin (r+r+2) → ℝ) (c : ℝ) (b : Fin s → ℝ) :=
  avg (fun σ => Ex fun z => shifted b (-row r a c σ + lin (contrast r (a ∘ σ)) z))

lemma contrast_energy (a : Fin (r+r+2 : ℕ) → ℝ) (σ : Perm (r+r+2 : ℕ)) (q c : ℝ) :
    dot a a + q*c^2 + changeE (layout r) a q c σ =
      q*row r a c σ^2 + dot (contrast r (a ∘ σ)) (contrast r (a ∘ σ)) := by
  have hp : dot a a = dot (a ∘ σ) (a ∘ σ) := by
    exact (Equiv.sum_comp σ (fun i => a i * a i)).symm
  have he : (∑ k, (layout r).part a k σ) =
      -2 * dot (front r (front (r+r) (a ∘ σ))) (back r (front (r+r) (a ∘ σ))) := by
    rw [dot,mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [Marked.part,onPair,quad,layout,front,back,Function.comp_apply,zero_mul,zero_add,add_zero]
  rw [hp,dot_split (k := r+r),dot_split (k := r),changeE,Marked.cost,he,
    contrast,dot_sub_self]
  rw [dot_self_eq (back (r+r) (a ∘ σ)),Fin.sum_univ_two]
  simp only [row,Marked.mark,onPair,quad,layout,back,Function.comp_apply]
  ring

lemma shifted_join (d : Fin r → ℝ) (b : Fin s → ℝ) (u : ℝ) :
    (Ex fun z => shifted b (u + lin d z)) = shifted (Fin.append d b) u := by
  unfold shifted
  rw [Y.Ex_join (finSumFinEquiv : Fin r ⊕ Fin s ≃ _)]
  simp only [lin_split,front_append,back_append,add_assoc]

lemma support_ge (a : Fin (r+r+2 : ℕ) → ℝ) (ha : ∑ i, a i = 0) (c : ℝ) (b : Fin s → ℝ) :
    |c| ≤ support r a c b := by
  have hh : avg (row r a c) = c := by
    unfold row
    rw [avg_add,avg_add,avg_const,avg_coord,avg_coord,μ,ha,zero_div,add_zero,add_zero]
  have hu : |avg (row r a c)| ≤ avg (fun σ => |row r a c σ|) := by
    unfold avg
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Perm (r+r+2 : ℕ))) : (0:ℝ) ≤ _)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
  rw [hh] at hu
  apply hu.trans
  apply avg_mono
  intro σ
  rw [shifted_join,shifted_neg]
  exact shifted_abs _ _

lemma support_test (a : Fin (r+r+2 : ℕ) → ℝ) (ha : ∑ i, a i = 0) (hn : 3 < (r+r+2 : ℕ))
    (c : ℝ) (b : Fin s → ℝ) {q R : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hγ : 0 < gamma (r+r+2 : ℕ) q)
    (hen : dot a a + dot b b + (r+r+2 : ℕ)*c^2/((r+r+2 : ℕ)+4:ℝ) = 1)
    (ht : Test (r+r+2 : ℕ) q R) :
    R ≤ support r a c b - 2*|c|/((r+r+2 : ℕ)+4:ℝ) := by
  have he (σ : Perm (r+r+2 : ℕ)) : dot b b + dot a a + q*c^2 + changeE (layout r) a q c σ =
      dot b b + (q*row r a c σ^2 + dot (contrast r (a ∘ σ)) (contrast r (a ∘ σ))) := by
    rw [← contrast_energy]; ring
  apply apply_test (layout r) ha hn rfl hq hq' hγ (dot_self_nonneg b) hen
    (support_ge a ha c b) _ _ ht
  · intro σ
    rw [he]
    exact add_nonneg (dot_self_nonneg _) (add_nonneg (by positivity) (dot_self_nonneg _))
  unfold support
  rw [← avg_mul]
  apply avg_mono
  intro σ
  rw [he,shifted_join,mul_pow,sq_sqrt (by linarith : 0 ≤ 1-q)]
  have h := (div_le_iff₀' (show 0 < √(2:ℝ) by positivity)).mp
    (shifted_lower (Fin.append (contrast r (a ∘ σ)) b) (-row r a c σ))
  rw [dot_split (k := r), front_append,back_append,neg_sq] at h
  apply le_trans _ h
  apply sqrt_le_sqrt
  unfold row
  exact le_of_eq (by ring)

end
end Halfspace.Two.Lone
