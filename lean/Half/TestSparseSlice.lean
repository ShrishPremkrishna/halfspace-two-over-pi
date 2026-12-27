import Half.TestSparseGrid

/-! # An integer upper sum with a fixed split of the shift norm -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section

structure SparseSpec where
  j : ℕ
  a : ℤ
  c : ℤ

abbrev SparseSpec.Selection (s : SparseSpec) {n : ℕ} (k : Fin n → ℤ) :=
  Pick k s.j (micro s.a) (micro s.c)

def edgeWave {n : ℕ} (k : Fin n → ℤ) (v : Fin n → ℝ) (z t : ℝ) :=
  window (unitBlock k) v z (√(mass k)*t)

lemma edge_cont {n : ℕ} (k : Fin n → ℤ) (v : Fin n → ℝ) (z : ℝ) :
    Continuous (edgeWave k v z) := by unfold edgeWave; fun_prop

variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {s : SparseSpec}
  {x y w r f g A : ℤ} {z : ℝ}

structure SliceInput (p : s.Selection k) (v : Fin n → ℝ) (z : ℝ) (w r : ℤ) : Prop where
  large : 308 ≤ mass k
  odd : 0 ≤ micro s.a
  rest : 0 ≤ micro s.c
  oddPos : 0 ≤ micro w
  restPos : 0 ≤ micro r
  oddSq : ∑ i ∈ p.S, (z*v i)^2 ≤ (micro w)^2
  restSq : ∑ i ∈ p.Sᶜ, (z*v i)^2 ≤ (micro r)^2

def sliceGuard (s : SparseSpec) (w x y f g : ℤ) : Bool :=
  decide (0 ≤ x ∧ x ≤ y ∧ y ≤ 4500000) &&
    sineCheck s.j ((s.a*y+1000000*w)^2) f &&
    sineCheck s.j ((s.a*y)^2+(1000000*w)^2) g

def sliceCost (s : SparseSpec) (r x y f g : ℤ) :=
  (y-x)*(f+g)*upperExp ((lowerArg s.c x r)^2)

lemma SliceInput.cell {p : s.Selection k} (h : SliceInput p v z w r)
    (hc : sliceGuard s w x y f g = true) :
    backArea k (edgeWave k v z) (micro x) (micro y) ≤ fineUnit (sliceCost s r x y f g)/2 := by
  obtain ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨he,hf⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hx,hy,hu⟩ := of_decide_eq_true he
  obtain ⟨hx',hy',hu'⟩ := grid_ends hx hy hu
  have h₁ := sine_valid hf
  have h₂ := sine_valid hg
  rw [fine_add_sq] at h₁
  rw [fine_sq_add] at h₂
  let M := max 0 (micro s.c*micro x-micro r)
  have hp : 0 < mass k := by linarith only [h.large]
  have h₀ (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ π/12) (hl : micro x ≤ √(mass k)*u)
      (hh : √(mass k)*u ≤ micro y) :
      edgeWave k v z (π/2-u) ≤ (micro f+micro g)/2 * bell M := by
    have hb := mul_le_mul_of_nonneg_left hh h.odd
    have hn := mul_nonneg h.odd (hx'.trans hl)
    refine (p.shift hp h.odd h.rest hu hu' h.restPos h.oddPos h.oddSq h.restSq h₁ h₂
      (pow_le_pow_left₀ (add_nonneg hn h.oddPos) (by linarith only [hb]) 2)
      (by linarith only [pow_le_pow_left₀ hn hb 2])).trans ?_
    have hM : 0 ≤ M := le_max_left _ _
    exact mul_le_mul_of_nonneg_left (bell_anti hM (max_le_max le_rfl
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hl h.rest) _)))
      (div_nonneg (add_nonneg h₁.2.1 h₂.2.1) (by norm_num))
  obtain ⟨h₃,h₄⟩ := arg_floor s.c x r
  have hb : bell M ≤ pico (upperExp ((lowerArg s.c x r)^2)) :=
    (bell_anti h₃ h₄).trans (bell_grid _)
  refine (back_cell h.large ((edge_cont _ _ _).intervalIntegrable _ _) hx' hy' hu' h₀).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (div_nonneg (add_nonneg h₁.2.1 h₂.2.1) (by norm_num : (0:ℝ) ≤ 2)))
    (sub_nonneg.mpr hy')).trans_eq ?_
  unfold fineUnit sliceCost micro pico
  push_cast
  ring

abbrev SliceRow := ℤ × ℤ × ℤ

def sliceCheck (s : SparseSpec) (w r : ℤ) : List SliceRow → ℤ → ℤ → Bool
  | [], x, A => decide (x = 4500000 ∧ 0 ≤ A)
  | (y,f,g)::l, x, A => sliceGuard s w x y f g &&
      sliceCheck s w r l y (A-sliceCost s r x y f g)

lemma SliceInput.sum {p : s.Selection k} (h : SliceInput p v z w r) (l : List SliceRow)
    (hc : sliceCheck s w r l x A = true) :
    backArea k (edgeWave k v z) (micro x) 4.5 ≤ fineUnit A/2 := by
  induction l generalizing x A with
  | nil =>
    obtain ⟨rfl,ha⟩ := of_decide_eq_true hc
    rw [show micro 4500000 = 4.5 by norm_num [micro],backArea,integral_same,mul_zero]
    unfold fineUnit
    positivity
  | cons row l ih =>
    obtain ⟨y,f,g⟩ := row
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hx,hy,hu⟩ := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1
    obtain ⟨hx',hy',hu'⟩ := grid_ends hx hy hu
    rw [backArea_add h.large ((edge_cont _ _ _).intervalIntegrable _ _) hx' hy' hu' le_rfl]
    refine (add_le_add (h.cell ha) (ih hb)).trans_eq ?_
    unfold fineUnit
    push_cast
    ring

end
end Halfspace.Two.Test
