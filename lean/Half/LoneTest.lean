import Half.EnergyTest

/-! # Scalar criterion for one two and an even number of ones -/

namespace Halfspace.Two.Lone
open Finset Real Y.Matching
noncomputable section
variable {n r : ℕ}

/-- First moment and upper second moment, both multiplied by denom. -/
def first (m q B A : ℝ) := B*denom m + e m q * A
def upper (m q B A c : ℝ) :=
  B^2*denom m + 2*B*e m q*A + (a0 m q - gamma m q/m)*A^2 +
    (k m q + j m q ^ 2 / (4*gamma m q))*c^2*A

def Test (m q R : ℝ) : Prop :=
  ∀ A F c U : ℝ, 0 ≤ A → 0 ≤ F → 0 ≤ c → c ≤ U →
    A+F+m*c^2/(m+4) = 1 →
    let B := F+A+q*c^2
    0 ≤ upper m q B A c →
    first m q B A ^ 3 ≤ (2*U^2-(1-q)*c^2) * upper m q B A c * denom m ^ 2 →
    R ≤ U - 2*c/(m+4)

lemma energy_moments (p : Marked n r) {a : Fin n → ℝ}
    (ha : ∑ i, a i = 0) (hn : 2 < n) (hr : n = r+r+2)
    {q : ℝ} (hγ : 0 < gamma n q) (c B : ℝ) :
    let A := dot a a
    let Y := fun σ => B + changeE p a q c σ
    denom n * avg Y = first n q B A ∧
    denom n * avg (fun σ => Y σ^2) ≤ upper n q B A |c| := by
  intro A Y
  obtain ⟨h₁,h₂⟩ := moments p ha hn hr q c
  constructor
  · unfold Y first A
    rw [avg_add,avg_const, mul_add,h₁,mul_comm (denom n) B]
  have hp := cubic_absorb (dot_self_nonneg a) (by positivity) hγ
    (cubic_cs a ha (by omega)) (j n q * c)
  unfold Y upper A
  simp only [add_sq,avg_add,avg_const,avg_mul,sq_abs]
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [congrArg (2*B * ·) h₁,h₂,hp]

lemma apply_test (p : Marked n r) {a : Fin n → ℝ}
    (ha : ∑ i, a i = 0) (hn : 3 < n) (hr : n = r+r+2)
    {q c F U R : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hγ : 0 < gamma n q)
    (hF : 0 ≤ F) (hen : dot a a+F+n*c^2/(n+4) = 1) (hc : |c| ≤ U)
    (hY : ∀ σ, 0 ≤ F + dot a a + q*c^2 + changeE p a q c σ)
    (hu : avg (fun σ => √((√(1-q) * (c + a (σ p.i) + a (σ p.j)))^2 +
      (F + dot a a + q*c^2 + changeE p a q c σ))) ≤ √2 * U)
    (ht : Test n q R) : R ≤ U - 2*|c|/(n+4) := by
  let B := F + dot a a + q*c^2
  let Y := fun σ => B + changeE p a q c σ
  let u := fun σ : Perm n => √(1-q) * (c + a (σ p.i) + a (σ p.j))
  have hm : avg u ^ 2 = (1-q)*c^2 := by
    unfold u
    rw [avg_mul,avg_add,avg_add,avg_const,G.avg_coord,G.avg_coord,G.μ,ha,
      zero_div,add_zero,add_zero,mul_pow,sq_sqrt (by linarith)]
  have h := avg_reserve u Y hY hu
  rw [hm] at h
  have hd : 0 < denom n := by
    have h' : (3:ℝ) < n := by exact_mod_cast hn
    unfold denom
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hw : 0 ≤ 2*U^2-(1-q)*c^2 := by
    nlinarith [sq_abs c,pow_le_pow_left₀ (abs_nonneg c) hc 2,mul_nonneg hq (sq_nonneg c)]
  obtain ⟨h₁,h₂⟩ := energy_moments p ha (by omega) hr hγ c B
  apply ht (dot a a) F |c| U (dot_self_nonneg a) hF (abs_nonneg _) hc (by rwa [sq_abs])
  · rw [sq_abs]
    apply le_trans _ h₂
    exact mul_nonneg hd.le (by unfold avg; positivity)
  rw [sq_abs,← h₁]
  change (denom n * avg Y)^3 ≤ _ * upper n q B _ |c| * _
  have hh := mul_le_mul_of_nonneg_left h (pow_nonneg hd.le 3)
  have ht' := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hw (sq_nonneg (denom n)))
  change _ * (denom n * avg (fun σ => Y σ^2)) ≤ _ at ht'
  linarith only [hh,ht']

end
end Halfspace.Two.Lone
