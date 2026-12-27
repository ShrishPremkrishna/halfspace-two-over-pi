import Half.EdgeExpand

/-! # Moments of the cross term between triples -/
namespace Halfspace.Two.Sample
open G Y.Matching Finset
noncomputable section
variable {h m n k l t : ℕ}

lemma coord_zero (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (i : Fin n) :
    avg (fun σ => a (σ i)) = 0 := by rw [avg_coord,μ,ha,zero_div]

lemma coord_sq (a : Fin n → ℝ) (i : Fin n) :
    avg (fun σ => a (σ i)*a (σ i)) = dot a a / n :=
  avg_coord (fun j => a j*a j) i

lemma coord_cross (a : Fin n → ℝ) (ha : ∑ i, a i = 0) {i j : Fin n} (hij : i ≠ j)
    (hn : 2 ≤ n) : avg (fun σ => a (σ i)*a (σ j)) = -dot a a / pairs n := by
  rw [eq_div_iff (Edge.pos hn).ne',mul_comm,pairs,draw_prod hij,ha,zero_mul,zero_sub,dot]

lemma light_sq (u : Fin (l+l+(t+t)) → ℝ) (hu : ∑ i, u i = 0)
    (hl : 2 ≤ l+l+(t+t)) (i : Fin t) :
    let m := (↑(l+l+(t+t):ℕ):ℝ)
    avg (fun τ => lightRow l t (u ∘ τ) i * lightRow l t (u ∘ τ) i) =
      2*(m-2)*dot u u/pairs m := by
  have hj := (lightBand l t).uv (.inr i) (.inr i)
  change Fin.natAdd (l+l) (Fin.castAdd t i) ≠ Fin.natAdd (l+l) (Fin.natAdd t i) at hj
  intro m
  simp only [lightRow,Pi.add_apply,front,back,Function.comp_apply,add_mul,mul_add,
    avg_add,coord_sq,coord_cross u hu hj hl,coord_cross u hu hj.symm hl]
  have hm : 2 ≤ m := by unfold m; exact_mod_cast hl
  change dot u u / m + -dot u u / pairs m + (-dot u u / pairs m + dot u u / m) = _
  have h₁ : 0 < m := by linarith
  have h₂ : 0 < m-1 := by linarith
  unfold pairs; field_simp; ring

lemma light_cross (u : Fin (l+l+(t+t)) → ℝ) (hu : ∑ i, u i = 0)
    (hl : 2 ≤ l+l+(t+t)) {i j : Fin t} (hij : i ≠ j) :
    avg (fun τ => lightRow l t (u ∘ τ) i * lightRow l t (u ∘ τ) j) =
      -4*dot u u/pairs (↑(l+l+(t+t):ℕ)) := by
  let p := lightBand l t
  have hne : (Sum.inr i : Fin l ⊕ Fin t) ≠ Sum.inr j := by simpa
  change avg (fun τ => (u (τ (p.u (.inr i)))+u (τ (p.v (.inr i)))) *
    (u (τ (p.u (.inr j)))+u (τ (p.v (.inr j))))) = _
  simp only [add_mul,mul_add,avg_add,coord_cross u hu (p.left.ne hne) hl,
    coord_cross u hu (p.right.ne hne) hl,coord_cross u hu (p.uv _ _) hl,
    coord_cross u hu (p.uv _ _).symm hl]
  ring

lemma double_square (x : Perm h → Fin t → ℝ) (y : Perm m → Fin t → ℝ)
    (d e f g : ℝ)
    (hx : ∀ i, avg (fun σ => x σ i*x σ i) = d)
    (hy : ∀ i, avg (fun τ => y τ i*y τ i) = e)
    (hx' : ∀ i j, i ≠ j → avg (fun σ => x σ i*x σ j) = f)
    (hy' : ∀ i j, i ≠ j → avg (fun τ => y τ i*y τ j) = g) :
    (avg fun σ => avg fun τ => (-2*dot (x σ) (y τ))^2) =
      4*(t*(d*e)+t*((t:ℝ)-1)*(f*g)) := by
  have ht (i j : Fin t) :
      (avg fun σ => avg fun τ => (x σ i*y τ i)*(x σ j*y τ j)) =
        f*g + (if i=j then d*e-f*g else 0) := by
    simp only [mul_mul_mul_comm (x _ i) (y _ i) (x _ j) (y _ j),avg_mul,avg_mul']
    by_cases hij : i=j
    · subst j; rw [hx,hy,ite_eq_left rfl]; ring
    rw [hx' i j hij,hy' i j hij,ite_eq_right hij,add_zero]
  simp only [mul_pow,avg_mul]
  simp only [dot,sq,sum_mul,mul_sum,avg_sum,ht,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def crossSq (h m t A B : ℝ) :=
  4*(t*((B/h)*(2*(m-2)*A/pairs m))+t*(t-1)*((-B/pairs h)*(-4*A/pairs m)))

lemma cross_square (v : Fin (k+k+t) → ℝ) (u : Fin (l+l+(t+t)) → ℝ)
    (hv : ∑ i, v i = 0) (hu : ∑ i, u i = 0) (hk : 2 ≤ k+k+t) (hl : 2 ≤ l+l+(t+t)) :
    (avg fun σ => avg fun τ => cross k l t v u σ τ ^ 2) =
      crossSq (↑(k+k+t:ℕ)) (↑(l+l+(t+t):ℕ)) t (dot u u) (dot v v) := by
  unfold cross crossSq
  refine double_square (fun σ => heavyRow k t (v ∘ σ)) (fun τ => lightRow l t (u ∘ τ))
    _ _ _ _ (fun i => coord_sq v _) (light_sq u hu hl) ?_ (fun _ _ hij => light_cross u hu hl hij)
  intro i j hij
  exact coord_cross v hv (show Fin.natAdd (k+k) i ≠ Fin.natAdd (k+k) j by simpa) hk

end
end Halfspace.Two.Sample
