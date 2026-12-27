import Half.EdgeLayout

/-! # Expansion of the sampled energy after centering both groups -/
namespace Halfspace.Two.Sample
open G Y.Matching Finset Edge
noncomputable section
variable {k l t q : ℕ}

def cross (k l t : ℕ) (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ)
    (σ : Perm (k+k+t)) (τ : Perm (l+l+(t+t))) :=
  -2*dot (heavyRow k t (v ∘ σ)) (lightRow l t (u ∘ τ))

def base {h m : ℕ} (t : ℕ) (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) (c : ℝ) :=
  dot v v + dot u u + dot b b + t*c^2

lemma center_pair (v : Fin (k+k+t) → ℝ) (σ : Perm (k+k+t)) :
    contrast k (v ∘ σ) = contrast k (centered v ∘ σ) := by
  ext i
  simp [contrast,front,back,centered]

lemma center_row (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ)
    (σ : Perm (k+k+t)) (τ : Perm (l+l+(t+t))) :
    row k l t (v ∘ σ) (u ∘ τ) =
      (fun _ => δ v u) + (heavyRow k t (centered v ∘ σ) - lightRow l t (centered u ∘ τ)) := by
  ext i
  simp only [row,heavyRow,lightRow,front,back,Pi.sub_apply,Pi.add_apply,
    Function.comp_apply,centered,δ]
  ring

lemma shift_dot (v u : Fin t → ℝ) (c : ℝ) :
    dot ((fun _ => c) + (v-u)) ((fun _ => c) + (v-u)) =
      t*c^2 + 2*c*(∑ i, v i) - 2*c*(∑ i, u i) + dot v v - 2*dot v u + dot u u := by
  rw [dot_add_self,dot_sub_self,dot_sub_right]
  simp only [dot,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  ring

lemma expand (hk : 0 < k+k+t) (_hl : 0 < l+l+(t+t)) (v : Fin (k+k+t) → ℝ)
    (u : Fin (l+l+(t+t)) → ℝ) (b : Fin q → ℝ) (σ : Perm (k+k+t)) (τ : Perm (l+l+(t+t))) :
    energy k l t (v ∘ σ) (u ∘ τ) b =
      base t (centered v) (centered u) b (δ v u) +
      H k t (centered v) (δ v u) σ + L l t (centered u) (δ v u) τ +
      cross k l t (centered v) (centered u) σ τ := by
  rw [energy,center_pair v,center_pair u,center_row,shift_dot,base,cross]
  linarith only [heavy_cost (centered v) (centered_sum hk v) (δ v u) σ,
    light_cost (centered u) (δ v u) τ]

lemma H_mean (v : Fin (k+k+t) → ℝ) (hv : ∑ i, v i = 0) (c : ℝ) (hk : 2 ≤ k+k+t) :
    avg (H k t v c) = 2*k*dot v v/pairs (↑(k+k+t:ℕ)) := by
  rw [H,Edge.first _ hv hk]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma L_mean (u : Fin (l+l+(t+t)) → ℝ) (hu : ∑ i, u i = 0) (c : ℝ)
    (hl : 2 ≤ l+l+(t+t)) :
    avg (L l t u c) = (2*l-2*t)*dot u u/pairs (↑(l+l+(t+t):ℕ)) := by
  rw [L,Edge.first _ hu hl,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma H_square (v : Fin (k+k+t) → ℝ) (hv : ∑ i, v i = 0) (c : ℝ) :
    avg (fun σ => H k t v c σ ^ 2) =
      Edge.square v (-2*k) (-2*c*k) (4*k) (4*c^2*k) (4*c*k) := by
  rw [H,Edge.second _ hv]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1 <;> ring

lemma L_square (u : Fin (l+l+(t+t)) → ℝ) (hu : ∑ i, u i = 0) (c : ℝ) :
    avg (fun τ => L l t u c τ ^ 2) =
      Edge.square u (2*t-2*l) (-2*c*t) (4*(l+t)) (4*c^2*t) (-4*c*t) := by
  rw [L,Edge.second _ hu]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1 <;> ring

end
end Halfspace.Two.Sample
