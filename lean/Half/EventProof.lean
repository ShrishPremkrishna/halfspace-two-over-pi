import Half.EventSum
import Half.EventCell

/-! # Test the original strict halfspace with the projected direction -/
namespace Halfspace.Two.Event.Plan
open Real Finset G Y.Matching
noncomputable section
variable {i j k q : ℕ} {p : Plan} {V : Vec i j k q}

lemma average (f : Cube (i+j+k+q) → ℝ) :
    Ex f = Ex fun x : Cube i => Ex fun y : Cube j => Ex fun z : Cube k =>
      avg fun σ => avg fun τ => avg fun ρ => Ex fun d : Cube q =>
        f (sample (shuffle σ x) (shuffle τ y) (shuffle ρ z) d) := by
  have h (σ : Perm i) (τ : Perm j) (ρ : Perm k) :
      (Ex fun x => Ex fun y => Ex fun z => Ex fun d =>
        f (sample (shuffle σ x) (shuffle τ y) (shuffle ρ z) d)) = Ex f := by
    rw [Ex_equiv (shuffle σ) (fun x => Ex fun y => Ex fun z => Ex fun d =>
      f (sample x (shuffle τ y) (shuffle ρ z) d))]
    conv => rhs; rw [Y.Ex_join (finSumFinEquiv : Fin (i+j+k) ⊕ Fin q ≃ _),
      triple_mean (h := i) (k := j) (q := k)]
    refine Ex_congr fun x => ?_
    rw [Ex_equiv (shuffle τ) (fun y => Ex fun z => Ex fun d => f (sample x y (shuffle ρ z) d))]
    exact Ex_congr fun y => Ex_equiv (shuffle ρ) (fun z => Ex fun d => f (sample x y z d))
  simp only [ex_avg,h,avg_const]

def direction (s : Split (H i j k q) (p.S i j k q) V) := s.N.vec+s.c • p.S i j k q

lemma direction_norm (s : Split (H i j k q) (p.S i j k q) V) :
    dot (H i j k q + (p.t:ℝ) • direction s) (H i j k q + (p.t:ℝ) • direction s) =
      (i:ℝ)+4*j+9*k+(p.t:ℝ)^2 := by
  have h : dot (direction s) (direction s) = 1 := by
    rw [direction,dot_add_self,dot_smul_right,dot_comm s.N.vec (p.S i j k q),
      show dot (p.S i j k q) s.N.vec = 0 from s.N.perp _ _ _,
      dot_smul_left,dot_smul_right,s.N.norm]
    linarith only [s.norm]
  have ho : dot (H i j k q) (direction s) = 0 := s.perp
  rw [dot_add_self,dot_smul_right,ho,dot_smul_left,dot_smul_right,h,H,grp_dot]
  ring

lemma lower (hp : p.valid i j k = true) (s : Split (H i j k q) (p.S i j k q) V)
    (x : Cube i) (y : Cube j) (z : Cube k) :
    (p.price i j k (level x) (level y) (level z)).atReal s.c ≤
      avg fun σ => avg fun τ => avg fun ρ => Ex fun d =>
        let X := sample (shuffle σ x) (shuffle τ y) (shuffle ρ z) d
        Real.sign (lin (H i j k q+V) X) * lin (H i j k q+(p.t:ℝ) • direction s) X := by
  refine le_trans (cell hp s (level_real x) (level_real y) (level_real z)) (le_of_eq ?_)
  refine avg_congr fun σ => avg_congr fun τ => avg_congr fun ρ => Ex_congr fun d => ?_
  have h (X : Cube (i+j+k+q)) : lin V X =
      lin (grp i j k q s.a s.d s.e) X + s.b*lin (direction s) X := by
    exact (congrArg (fun w => lin w X) s.form).trans (by rw [lin_add,lin_smul]; rfl)
  dsimp only
  simp only [lin_add,h,lin_smul,direction,S,H,lin_grp,
    Noise.vec,lin_cat,shuffled_total]
  simp only [level_real]
  unfold score proj
  push_cast
  congr 1
  · congr 1; ring
  · ring

theorem stable_ordered (hp : p.check i j k = true) (hw : dot V V ≤ 0.7^2)
    (hf : Strict (H i j k q+V)) : 2/π < W (H i j k q+V) := by
  have hv := (Bool.and_eq_true_iff.mp hp).1
  obtain ⟨s⟩ := decompose hv hw hf
  have hb := test_le (H i j k q+V) (H i j k q+(p.t:ℝ) • direction s)
  rw [direction_norm, average (i := i) (j := j) (k := k) (q := q)] at hb
  have h := (checked hp s.c).trans_le ((Ex_mono fun x => Ex_mono fun y =>
    Ex_mono fun z => lower hv s x y z).trans hb)
  by_contra! hh
  exact h.not_ge (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh (by positivity)))

end
end Halfspace.Two.Event.Plan
