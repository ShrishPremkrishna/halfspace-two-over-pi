import Half.TestHighGuard

/-! # Summing certified outer rectangles -/
namespace Halfspace.Two.Test
open Real intervalIntegral
variable {r z x y w A B : ℤ}

abbrev Tile := ℤ × ℤ × ℤ × ℤ × ℤ

def tiled (r z y : ℤ) : List Tile → ℤ → ℤ → Bool
  | [], x, A => decide (x = y ∧ 0 ≤ A)
  | (w,a,b,p,m)::l, x, A => lineGuard r x w a b p m &&
      tiled r z y l w (A-costUnit x w ((m-z)^2))

def Tiles (r z x y A : ℤ) : Prop :=
  micro x ≤ micro y ∧ ∀ {n : ℕ} {k : Fin n → ℤ} {C : ℝ} {f : ℝ → ℝ},
    ArcInput k r z C f →
    √(mass k)*(∫ t in micro x..micro y, f t) ≤ C*17.55*atto A

lemma tiles_checked (l : List Tile) (hy : micro y ≤ 1.31) (hc : tiled r z y l x A = true) :
    Tiles r z x y A := by
  induction l generalizing x A with
  | nil =>
    obtain ⟨rfl,ha⟩ := of_decide_eq_true hc
    refine ⟨le_rfl,?_⟩
    intro n k C f h
    rw [integral_same,mul_zero]
    have := h.pos
    unfold atto
    positivity
  | cons p l ih =>
    obtain ⟨w,a,b,p,m⟩ := p
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hs,hw,_⟩ := line_valid hh
    obtain ⟨hu,hv⟩ := ih ht
    refine ⟨hw.trans hu,?_⟩
    intro n k C f h
    rw [← integral_add_adjacent_intervals (h.part hs.left hs.right hw)
      (h.part (hs.left.trans hw) hy hu),mul_add]
    refine (add_le_add (h.cell hh) (hv h)).trans_eq ?_
    unfold atto
    push_cast
    ring

lemma Tiles.add (h : Tiles r z x w A) (g : Tiles r z w y B)
    (hx : 0.4 ≤ micro x) (hy : micro y ≤ 1.31) : Tiles r z x y (A+B) := by
  refine ⟨h.1.trans g.1,?_⟩
  intro n k C f hi
  rw [← integral_add_adjacent_intervals (hi.part hx (g.1.trans hy) h.1)
    (hi.part (hx.trans h.1) hy g.1),mul_add]
  refine (add_le_add (h.2 hi) (g.2 hi)).trans_eq ?_
  simp [atto,add_div,mul_add]

lemma Tiles.total {n : ℕ} {k : Fin n → ℤ} {C L : ℝ} {f : ℝ → ℝ}
    (h : Tiles r z 400000 1310000 A) (hi : ArcInput k r z C f)
    (ha : 17.55*atto A ≤ L) :
    √(mass k)*(∫ t in (0.4:ℝ)..1.31, f t) ≤ C*L := by
  have he := h.2 hi
  rw [show micro 400000 = 0.4 by norm_num [micro],show micro 1310000 = 1.31 by norm_num [micro],
    mul_assoc C] at he
  exact he.trans (mul_le_mul_of_nonneg_left ha hi.pos)

end Halfspace.Two.Test
