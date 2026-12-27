import Half.EdgeVariance

/-! # Integrate the squared norm over the walk length -/
namespace Halfspace.Two.Sample
open G Y.Matching Halfspace.Two.Count Real
noncomputable section
variable {h m q : ℕ}

def heavyV (v : Fin h → ℝ) (c T U : ℝ) :=
  variance v c (-2) ((h-T)/2) ((h^2-2*h*T+U)/4) (h*T-U)
def lightV (u : Fin m → ℝ) (c T U : ℝ) :=
  variance u c 4 (m/2) ((m/2)^2-2*m*T+4*U) (2*m*T-4*U)

lemma law_h (v : Fin h → ℝ) (hh : 2 ≤ h) (hv : ∑ i, v i = 0) (c T U : ℝ) :
    QuadLaw T U (vh v c) (heavyV v c T U) := by
  rw [show vh v c = fun t => heavyV v c t (t^2) by funext t; exact vh_eq v hh hv c t]
  refine QuadLaw.on_variance v c (-2) (fun t => (h-t)/2) (fun t => (h^2-2*h*t+t^2)/4)
    (fun t => h*t-t^2) _ _ _ ?_ ?_ ?_
  · exact ⟨h/2,-1/2,0,by intro t; ring,by ring⟩
  · exact ⟨h^2/4,-h/2,1/4,by intro t; ring,by ring⟩
  · exact ⟨0,h,-1,by intro t; ring,by ring⟩

lemma law_l (u : Fin m → ℝ) (hm : 2 ≤ m) (hu : ∑ i, u i = 0) (c T U : ℝ) :
    QuadLaw T U (vl u c) (lightV u c T U) := by
  rw [show vl u c = fun t => lightV u c t (t^2) by funext t; exact vl_eq u hm hu c t]
  refine QuadLaw.on_variance u c 4 (fun _ => m/2) (fun t => (m/2)^2-2*m*t+4*t^2)
    (fun t => 2*m*t-4*t^2) _ _ _ ?_ ?_ ?_
  · exact ⟨m/2,0,0,by intro t; ring,by ring⟩
  · exact ⟨(m/2)^2,-2*m,4,by intro t; ring,by ring⟩
  · exact ⟨0,2*m,-4,by intro t; ring,by ring⟩

def coupled (h m T U A B : ℝ) :=
  8*(T*(m-2)/(pairs m*h)+2*(U-T)/(pairs m*pairs h))*A*B

lemma law_cross (h m T U A B : ℝ) :
    QuadLaw T U (fun t => crossSq h m t A B) (coupled h m T U A B) := by
  refine ⟨0,8*((m-2)/(pairs m*h)-2/(pairs m*pairs h))*A*B,
    16/(pairs m*pairs h)*A*B,?_,?_⟩
  · intro t; simp only [crossSq]; ring
  · unfold coupled; ring

def slope (h m A B c : ℝ) := c^2-B/pairs h-4*A/pairs m
def integrated (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) (c T U : ℝ) :=
  first v u b c T ^ 2 + slope h m (dot u u) (dot v v) c ^ 2*(U-T^2) +
  heavyV v c T U + lightV u c T U + coupled h m T U (dot u u) (dot v v)

lemma law (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) (hh : 2 ≤ h) (hm : 2 ≤ m)
    (hv : ∑ i, v i = 0) (hu : ∑ i, u i = 0) (c T U : ℝ) :
    QuadLaw T U (first v u b c) (first v u b c T) ∧
    QuadLaw T U (second v u b c) (integrated v u b c T U) := by
  have ha (t : ℝ) : first v u b c t = first v u b c 0 + slope h m (dot u u) (dot v v) c*t :=
    by unfold first mh ml slope; ring
  obtain ⟨hf,hs⟩ := QuadLaw.affine (T := T) (U := U) ha
  exact ⟨hf,((hs.add (law_h v hh hv c T U)).add (law_l u hm hu c T U)).add
    (law_cross h m T U (dot u u) (dot v v))⟩

theorem integrated_bound (hh : 2 ≤ h) (hm : 2 ≤ m) (he : Even m)
    (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) {a : ℝ} (ha : 0 < a) :
    let T := t₁ h m
    let U := t₂ h m
    let W := first (centered v) (centered u) b (δ v u) T
    let Z := integrated (centered v) (centered u) b (δ v u) T U
    tieMass h m * (3*a^2*W-Z) ≤ 2*a^3*(√2*tieAbs v u b) := by
  intro T U W Z
  obtain ⟨hf,hs⟩ := law (centered v) (centered u) b hh hm
    (centered_sum (by omega) v) (centered_sum (by omega) u) (δ v u) T U
  obtain ⟨d,e,j,hp,hj⟩ := (hf.mul (3*a^2)).sub hs
  obtain ⟨f,ht,hf⟩ := exists_fiber v u b
  change d+e*T+j*U = 3*a^2*W-Z at hj
  rw [← hj,← ht,← mul_assoc (2*a^3) (√2) (onTie h m f)]
  have ht' : onTie h m (fun x => 2*a^3*√2*f x) = 2*a^3*√2*onTie h m f := by
    simp only [onTie,mul_assoc,mul]
  rw [← ht']
  apply transfer (by omega) hm he _ d e j
  intro t ht
  rw [← hp,walk]
  rw [Ex_mul_left,mul_assoc]
  obtain ⟨k,l,rfl,rfl⟩ := ht
  have hb := tangent v u b f hf ha
  rw [(moments hh hm v u b).1,(moments hh hm v u b).2] at hb
  exact hb

end
end Halfspace.Two.Sample
