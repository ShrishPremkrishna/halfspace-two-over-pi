import Half.EdgeCross

/-! # The sampled norm and its second moment before averaging over t -/
namespace Halfspace.Two.Sample
open G Y.Matching Finset
noncomputable section
variable {h m k l t q : ℕ}

lemma swap_avg (f : Perm h → Perm m → ℝ) :
    (avg fun σ => avg (f σ)) = avg fun τ => avg fun σ => f σ τ := by
  unfold avg
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

lemma uncoupled (p : ℝ) (x : Perm h → ℝ) (y : Perm m → ℝ) (z : Perm h → Perm m → ℝ)
    (hz : ∀ σ, avg (z σ) = 0) (hz' : ∀ τ, (avg fun σ => z σ τ) = 0) :
    (avg fun σ => avg fun τ => (p+x σ+y τ+z σ τ)^2) =
      (p+avg x+avg y)^2 + ((avg fun σ => x σ^2)-(avg x)^2) +
      ((avg fun τ => y τ^2)-(avg y)^2) + (avg fun σ => avg fun τ => z σ τ^2) := by
  have ht : (avg fun σ => avg fun τ => y τ*z σ τ) = 0 := by
    rw [swap_avg]
    simp only [avg_mul,hz',mul_zero,avg_const]
  have he (σ : Perm h) (τ : Perm m) :
      (p+x σ+y τ+z σ τ)^2 =
      p^2+x σ^2+y τ^2+2*p*x σ+2*p*y τ+2*(x σ*y τ) +
      2*((p+x σ)*z σ τ)+2*(y τ*z σ τ)+z σ τ^2 := by ring
  simp only [he,avg_add,avg_mul,avg_mul',hz,mul_zero,avg_const,ht]
  ring

lemma cross_right (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ)
    (hu : ∑ i, u i = 0) (σ : Perm (k+k+t)) : avg (cross k l t v u σ) = 0 := by
  unfold cross
  simp only [dot,avg_mul,avg_sum,lightRow,front,back,Pi.add_apply,Function.comp_apply,avg_add,
    coord_zero u hu,add_zero,mul_zero,sum_const_zero]

lemma cross_left (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ)
    (hv : ∑ i, v i = 0) (τ : Perm (l+l+(t+t))) :
    (avg fun σ => cross k l t v u σ τ) = 0 := by
  simp only [cross,dot,avg_mul,avg_sum,heavyRow,back,Function.comp_apply,avg_mul',
    coord_zero v hv,zero_mul,mul_zero,sum_const_zero]

def mh (h t B : ℝ) := (h-t)*B/pairs h
def ml (m t A : ℝ) := (m-4*t)*A/pairs m

def first (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) (c t : ℝ) :=
  dot v v + dot u u + dot b b + t*c^2 + mh h t (dot v v) + ml m t (dot u u)

def vh (v : Fin h → ℝ) (c t : ℝ) :=
  let r := ((h:ℝ)-t)/2
  Edge.square v (-2*r) (-2*c*r) (4*r) (4*c^2*r) (4*c*r) - mh h t (dot v v)^2

def vl (u : Fin m → ℝ) (c t : ℝ) :=
  let r := (m:ℝ)/2-t
  Edge.square u (2*t-2*r) (-2*c*t) (4*(r+t)) (4*c^2*t) (-4*c*t) - ml m t (dot u u)^2

def second (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) (c t : ℝ) :=
  first v u b c t ^ 2 + vh v c t + vl u c t + crossSq h m t (dot u u) (dot v v)

lemma mh_eq (k t : ℕ) (B : ℝ) : mh (↑(k+k+t:ℕ)) t B = 2*k*B/pairs (↑(k+k+t:ℕ)) := by
  rw [mh]; push_cast; ring

lemma ml_eq (l t : ℕ) (A : ℝ) :
    ml (↑(l+l+(t+t):ℕ)) t A = (2*l-2*t)*A/pairs (↑(l+l+(t+t):ℕ)) := by
  rw [ml]; push_cast; ring

lemma moments (hk : 2 ≤ k+k+t) (hl : 2 ≤ l+l+(t+t))
    (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ) (b : Fin q → ℝ) :
    (avg fun σ => avg fun τ => energy k l t (v ∘ σ) (u ∘ τ) b) =
      first (centered v) (centered u) b (δ v u) t ∧
    (avg fun σ => avg fun τ => energy k l t (v ∘ σ) (u ∘ τ) b ^ 2) =
      second (centered v) (centered u) b (δ v u) t := by
  have hv := centered_sum (by omega : 0 < k+k+t) v
  have hu := centered_sum (by omega : 0 < l+l+(t+t)) u
  simp only [expand (by omega : 0 < k+k+t) (by omega : 0 < l+l+(t+t))]
  constructor
  · simp only [first,base,avg_add,avg_const,cross_right _ _ hu,H_mean _ hv _ hk,
      L_mean _ hu _ hl,add_zero,mh_eq,ml_eq]
  · rw [uncoupled _ _ _ _ (cross_right _ _ hu) (cross_left _ _ hv),
      cross_square _ _ hv hu hk hl,H_square _ hv,L_square _ hu,H_mean _ hv _ hk,
      L_mean _ hu _ hl,second,first,base,vh,vl]
    dsimp only
    rw [show (↑(k+k+t:ℕ)-(t:ℝ))/2=k by push_cast; ring,
      show (↑(l+l+(t+t):ℕ):ℝ)/2-t=l by push_cast; ring,mh_eq,ml_eq]

end
end Halfspace.Two.Sample
