import Half.EdgeMoments

/-! # Scalar form of the two group variances

Use division by zero only for absent disjoint pairs. The heavy cubic
term at size two vanishes since the centered entries are opposite. -/
namespace Halfspace.Two.Sample
open Finset Edge
noncomputable section
variable {n : ℕ}

def variance (a : Fin n → ℝ) (c G D F L : ℝ) :=
  let N := (n:ℝ)
  let V := pairs N
  let A := dot a a
  4*D*(A^2-quart a)/V + 12*(F-D)*(A^2-2*quart a)/Marked.four N +
    4*c^2*L*A/V + 4*G*c*L*cube a/(V*(N-2)) - 4*F*A^2/V^2

lemma cubic_zero (a : Fin 2 → ℝ) (ha : ∑ i, a i = 0) : cube a = 0 := by
  rw [Fin.sum_univ_two] at ha
  rw [cube,Fin.sum_univ_two,show a 0 = -a 1 by linarith]
  ring

lemma expand_cubic (a : Fin n → ℝ) (hn : 2 ≤ n) (ha : ∑ i, a i = 0) (z : ℝ) :
    z*cube a/pairs n = z*((n:ℝ)-2)*cube a/(pairs n*(n-2:ℝ)) := by
  rcases hn.eq_or_lt with h|h
  · subst n; rw [cubic_zero a ha]; ring
  have h2 : (2:ℝ) < n := by exact_mod_cast h
  have hp := Edge.pos hn
  have hq : 0 < (n:ℝ)-2 := by linarith
  field_simp

lemma vh_eq (v : Fin n → ℝ) (hn : 2 ≤ n) (hv : ∑ i, v i = 0) (c t : ℝ) :
    vh v c t = variance v c (-2) ((n-t)/2) ((n^2-2*n*t+t^2)/4) (n*t-t^2) := by
  dsimp only [vh,Edge.square,mh,variance]
  rw [expand_cubic v hn hv]
  ring

lemma vl_eq (u : Fin n → ℝ) (hn : 2 ≤ n) (hu : ∑ i, u i = 0) (c t : ℝ) :
    vl u c t = variance u c 4 (n/2) ((n/2)^2-2*n*t+4*t^2) (2*n*t-4*t^2) := by
  dsimp only [vl,Edge.square,ml,variance]
  rw [expand_cubic u hn hu]
  ring

def QuadLaw (T U : ℝ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ a b c : ℝ, (∀ t, f t = a+b*t+c*t^2) ∧ a+b*T+c*U = z

namespace QuadLaw
variable {T U x y : ℝ} {f g : ℝ → ℝ}

lemma add (hf : QuadLaw T U f x) (hg : QuadLaw T U g y) :
    QuadLaw T U (fun t => f t + g t) (x+y) := by
  obtain ⟨a,b,c,h,rfl⟩ := hf
  obtain ⟨d,e,i,k,rfl⟩ := hg
  exact ⟨a+d,b+e,c+i,by intro t; simp only [h,k]; ring,by ring⟩

lemma sub (hf : QuadLaw T U f x) (hg : QuadLaw T U g y) :
    QuadLaw T U (fun t => f t - g t) (x-y) := by
  obtain ⟨a,b,c,h,rfl⟩ := hf
  obtain ⟨d,e,i,k,rfl⟩ := hg
  exact ⟨a-d,b-e,c-i,by intro t; simp only [h,k]; ring,by ring⟩

lemma mul (hf : QuadLaw T U f x) (s : ℝ) :
    QuadLaw T U (fun t => s*f t) (s*x) := by
  obtain ⟨a,b,c,h,rfl⟩ := hf
  exact ⟨s*a,s*b,s*c,by intro t; simp only [h]; ring,by ring⟩

lemma affine {a b : ℝ} (h : ∀ t, f t = a+b*t) :
    QuadLaw T U f (f T) ∧ QuadLaw T U (fun t => f t ^ 2) (f T ^ 2+b^2*(U-T^2)) := by
  exact ⟨⟨a,b,0,by intro t; simp only [h]; ring,by rw [h]; ring⟩,
    ⟨a^2,2*a*b,b^2,by intro t; simp only [h]; ring,by rw [h]; ring⟩⟩

lemma on_variance (a : Fin n → ℝ) (c G : ℝ) (d j l : ℝ → ℝ) (D J L : ℝ)
    (hd : QuadLaw T U d D) (hj : QuadLaw T U j J) (hl : QuadLaw T U l L) :
    QuadLaw T U (fun t => variance a c G (d t) (j t) (l t)) (variance a c G D J L) := by
  obtain ⟨d₀,d₁,d₂,hd,rfl⟩ := hd
  obtain ⟨j₀,j₁,j₂,hj,rfl⟩ := hj
  obtain ⟨l₀,l₁,l₂,hl,rfl⟩ := hl
  exact ⟨variance a c G d₀ j₀ l₀,variance a c G d₁ j₁ l₁,variance a c G d₂ j₂ l₂,
    by intro t; simp only [hd,hj,hl]; dsimp only [variance]; ring,
    by dsimp only [variance]; ring⟩

end QuadLaw
end
end Halfspace.Two.Sample
