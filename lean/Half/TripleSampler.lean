import Half.CountFiber
import Half.LoneSampler

/-! # Independent signs for the triples and the two groups of pairs -/
namespace Halfspace.Two.Sample
open G Y.Matching Halfspace.Two.Count Real
noncomputable section
variable {k l t q : ℕ}

def row (k l t : ℕ) (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ) :=
  back (k+k) v - front t (back (l+l) u) - back t (back (l+l) u)

def energy (k l t : ℕ) (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ)
    (b : Fin q → ℝ) :=
  dot (row k l t v u) (row k l t v u) +
    (dot (contrast k v) (contrast k v) + (dot (contrast l u) (contrast l u) + dot b b))

lemma energy_nonneg (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ) (b : Fin q → ℝ) :
    0 ≤ energy k l t v u b :=
  add_nonneg (dot_self_nonneg _) (add_nonneg (dot_self_nonneg _)
    (add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)))

lemma orient (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ)
    (x : Cube k) (y : Cube l) (z : Cube t) :
    lin v (left x z) + lin u (right y z) =
    0 + lin (row k l t v u) z + lin (contrast k v) x + lin (contrast l u) y := by
  rw [left,right,lin_triple,lin_triple,lin_neg,lin_neg,lin_split,lin_neg,lin_neg,
    row,contrast,contrast,lin_sub,lin_sub,lin_sub,lin_sub]
  ring

lemma conditional (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ) (b : Fin q → ℝ) :
    √(energy k l t v u b)/√2 ≤ Ex fun z => Ex fun x => Ex fun y =>
      shifted b (lin v (left x z) + lin u (right y z)) := by
  simp only [orient,Lone.shifted_join]
  have hs := shifted_lower (Fin.append (row k l t v u)
    (Fin.append (contrast k v) (Fin.append (contrast l u) b))) 0
  simpa only [dot_split (k := t),dot_split (k := k),dot_split (k := l),front_append,
    back_append,zero_pow (by decide : 2 ≠ 0),zero_add,energy] using hs

lemma bound (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ) (b : Fin q → ℝ)
    (f : ℝ → ℝ) (hf : ∀ x y, value x y = 0 → f (total x) = fiber v u b x y) :
    (avg fun σ => avg fun τ => √(energy k l t (v ∘ σ) (u ∘ τ) b))/√2 ≤ walk t f := by
  rw [simulate v u b f hf,← avg_div]
  apply avg_mono
  intro σ
  rw [← avg_div]
  exact avg_mono fun τ => conditional (v ∘ σ) (u ∘ τ) b

lemma minorant {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    3*a^2*z-z^2 ≤ 2*a^3*√z := by
  have ht := mul_nonneg (mul_nonneg (sqrt_nonneg z) (sq_nonneg (√z-a)))
    (show 0 ≤ √z+2*a by positivity)
  have he := sq_sqrt hz
  rw [← he] at *
  rw [sqrt_sq (sqrt_nonneg z)] at *
  linarith only [ht]

lemma tangent (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ) (b : Fin q → ℝ)
    (f : ℝ → ℝ) (hf : ∀ x y, value x y = 0 → f (total x) = fiber v u b x y)
    {a : ℝ} (ha : 0 < a) :
    3*a^2*(avg fun σ => avg fun τ => energy k l t (v ∘ σ) (u ∘ τ) b) -
      (avg fun σ => avg fun τ => energy k l t (v ∘ σ) (u ∘ τ) b ^ 2) ≤
      2*a^3*(√2*walk t f) := by
  have hb := (div_le_iff₀ (by positivity : (0:ℝ) < √2)).mp (bound v u b f hf)
  rw [mul_comm (walk t f)] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [← avg_mul,← avg_sub,← avg_mul]
  apply avg_mono
  intro σ
  rw [← avg_mul,← avg_sub,← avg_mul]
  exact avg_mono fun τ => minorant ha (energy_nonneg _ _ _)

end
end Halfspace.Two.Sample
