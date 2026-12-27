import Half.TestSparsePair

/-! # Simultaneous certificates for unshifted endpoint errors -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {s : SparseSpec}
  {x y f g b A B : ℤ} {d : ℝ}

def pairCheck (s : SparseSpec) (b : ℤ) : List SliceRow → ℤ → ℤ → ℤ → Bool
  | [], x, A, B => decide (x = 4500000 ∧ 0 ≤ A ∧ 0 ≤ B)
  | (y,f,g)::l, x, A, B => pairGuard s x y f g &&
      pairCheck s b l y (A-pairMean s x y f) (B-pairDrift s b x y f g)

namespace PairInput
variable {p : s.Selection k} (h : PairInput p b d v)
include h

lemma cell (hc : pairGuard s x y f g = true) :
    backArea k (fun t => -combined k d t) (micro x) (micro y) ≤ meanScale (pairMean s x y f) ∧
    backArea k (fun t => -driftIntegrand k v t) (micro x) (micro y) ≤
      driftScale (pairDrift s b x y f g) := by
  obtain ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨he,hf⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hx,hy,hu⟩ := of_decide_eq_true he
  obtain ⟨hx',hy',hu'⟩ := grid_ends hx hy hu
  constructor
  · have hi := (combined_integrable (by linarith only [h.large] : 1 < mass k) h.even d).neg
    refine (back_cell h.large hi hx' hy' hu' fun u hu ht hl hh =>
      h.mean_point hu ht hh hl hf).trans_eq ?_
    unfold pairMean meanScale micro pico
    push_cast
    ring
  have hi := (drift_inversion h.even v).integrable.neg
  refine (back_cell h.large hi hx' hy' hu' fun u hu ht hl hh =>
    h.drift_point hu ht hh hl hf hg).trans_eq ?_
  rw [show max 1 (micro (lowerArg s.c x 0)) = micro (max 1000000 (lowerArg s.c x 0)) by
    unfold micro; rw [Int.cast_max,← max_div_div_right (by norm_num)]; norm_num]
  unfold pairDrift driftScale micro pico
  dsimp only
  push_cast
  ring

lemma sum (l : List SliceRow) (hc : pairCheck s b l x A B = true) :
    backArea k (fun t => -combined k d t) (micro x) 4.5 ≤ meanScale A ∧
    backArea k (fun t => -driftIntegrand k v t) (micro x) 4.5 ≤ driftScale B := by
  induction l generalizing x A B with
  | nil =>
    obtain ⟨rfl,ha,hb⟩ := of_decide_eq_true hc
    simp only [show micro 4500000 = 4.5 by norm_num [micro],backArea,integral_same,mul_zero]
    unfold meanScale driftScale
    constructor <;> positivity
  | cons row l ih =>
    obtain ⟨y,f,g⟩ := row
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hx,hy,hu⟩ := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1
    obtain ⟨hx',hy',hu'⟩ := grid_ends hx hy hu
    obtain ⟨hm,hd⟩ := h.cell ha
    obtain ⟨hm',hd'⟩ := ih hb
    have hi := (combined_integrable (by linarith only [h.large] : 1 < mass k) h.even d).neg
    have hj := (drift_inversion h.even v).integrable.neg
    constructor
    · rw [backArea_add (f := fun t => -combined k d t) h.large hi hx' hy' hu' le_rfl]
      refine (add_le_add hm hm').trans_eq ?_
      unfold meanScale
      push_cast
      ring
    rw [backArea_add (f := fun t => -driftIntegrand k v t) h.large hj hx' hy' hu' le_rfl]
    refine (add_le_add hd hd').trans_eq ?_
    unfold driftScale
    push_cast
    ring

end PairInput

def PairPrice (s : SparseSpec) (b A B : ℤ) : Prop :=
  ∀ {m : ℕ} {k : Fin m → ℤ} {p : s.Selection k} {d : ℝ} {v : Fin m → ℝ},
    PairInput p b d v →
    backArea k (fun t => -combined k d t) 0 4.5 ≤ micro A ∧
    backArea k (fun t => -driftIntegrand k v t) 0 4.5 ≤ micro B

lemma pair_price (l : List SliceRow)
    (hc : pairCheck s b l 0 (100000000000000000000*A)
      (100000000000000000000000000000000000000*B) = true) :
    PairPrice s b A B := by
  intro m k p d v h
  have he := h.sum l hc
  rw [show micro 0 = 0 by norm_num [micro]] at he
  unfold meanScale driftScale at he
  push_cast at he
  exact ⟨he.1.trans_eq (by unfold micro; ring),he.2.trans_eq (by unfold micro; ring)⟩

end
end Halfspace.Two.Test
