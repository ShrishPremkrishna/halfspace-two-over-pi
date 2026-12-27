import Half.MatrixPoly

/-! # Concavity of the entries in the tie ratio

Both moments are affine in the ratio. The only quadratic terms left are
squares over a positive affine function, which enter with a minus sign.
A nonnegative matrix at both ends of an interval therefore suffices. -/
namespace Halfspace.Two.Form
open Sample Real
noncomputable section
variable {h m κ Z a x y z t : ℝ}

def along (h m κ Z a x : ℝ) : Quad ℝ :=
  entries h m x (h*m/2*x) (secondM h m x) a (κ*x) Z

def lightQ (h m x : ℝ) :=
  (4*4*(2*m*(h*m/2*x)-4*secondM h m x)/(pr m*(m-2)))^2/
    (4*light_g m (h*m/2*x) (secondM h m x))
def heavyQ (h m x : ℝ) :=
  (4*(-2)*(h*(h*m/2*x)-secondM h m x)/(pr h*(h-2)))^2/
    (4*heavy_g h (h*m/2*x) (secondM h m x))

lemma square_over {A B g k t : ℝ} (hg : 0 < g) (hk : 0 < k) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((1-t)*A+t*B)^2/(4*((1-t)*g+t*k)) ≤ (1-t)*(A^2/(4*g))+t*(B^2/(4*k)) := by
  have hp : 0 < (1-t)*g+t*k := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) hg.le) (mul_pos h hk)
  rw [← sub_nonneg]
  have he : (1-t)*(A^2/(4*g))+t*(B^2/(4*k))-((1-t)*A+t*B)^2/(4*((1-t)*g+t*k)) =
      (1-t)*t*(A*k-B*g)^2/(4*g*k*((1-t)*g+t*k)) := by
    have := hp.ne'
    field_simp
    ring
  rw [he]
  exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) h0) (sq_nonneg _)) (by positivity)

lemma light_line : light_g m (h*m/2*((1-t)*y+t*z)) (secondM h m ((1-t)*y+t*z)) =
    (1-t)*light_g m (h*m/2*y) (secondM h m y)+t*light_g m (h*m/2*z) (secondM h m z) := by
  simp only [light_g,gg,dj,secondM]; ring

lemma heavy_line : heavy_g h (h*m/2*((1-t)*y+t*z)) (secondM h m ((1-t)*y+t*z)) =
    (1-t)*heavy_g h (h*m/2*y) (secondM h m y)+t*heavy_g h (h*m/2*z) (secondM h m z) := by
  simp only [heavy_g,gg,dj,secondM]; ring

lemma lightQ_line (hy : 0 < light_g m (h*m/2*y) (secondM h m y))
    (hz : 0 < light_g m (h*m/2*z) (secondM h m z)) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    lightQ h m ((1-t)*y+t*z) ≤ (1-t)*lightQ h m y+t*lightQ h m z := by
  rw [lightQ,light_line]
  refine le_trans (le_of_eq ?_) (square_over hy hz h0 h1)
  congr 2
  simp only [secondM]; ring

lemma heavyQ_line (hy : 0 < heavy_g h (h*m/2*y) (secondM h m y))
    (hz : 0 < heavy_g h (h*m/2*z) (secondM h m z)) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    heavyQ h m ((1-t)*y+t*z) ≤ (1-t)*heavyQ h m y+t*heavyQ h m z := by
  rw [heavyQ,heavy_line]
  refine le_trans (le_of_eq ?_) (square_over hy hz h0 h1)
  congr 2
  simp only [secondM]; ring

def awLine (h m κ Z a x : ℝ) :=
  let T := h*m/2*x
  let U := secondM h m x
  cell (4*h+m+2*h*x-Z) a (κ*x) (qa m T+qw h m T)
    (qa m T*qw h m T-4/pr m*ratioC h m*(U-T^2)+4*(2*m*T-4*U)/pr m*ratioC h m/2) 1
def bwLine (h m κ Z a x : ℝ) :=
  let T := h*m/2*x
  let U := secondM h m x
  cell (4*h+m+2*h*x-Z) a (κ*x) (qb h T+qw h m T)
    (qb h T*qw h m T-1/pr h*ratioC h m*(U-T^2)+4*(h*T-U)/pr h*ratioC h m/2) 1

lemma aw_split : (along h m κ Z a x).aw =
    awLine h m κ Z a x-ratioC h m/2/(4*a^3)*lightQ h m x := by
  simp only [along,entries,upperQ,cell,awLine,lightQ,light_m,mx,light_g]
  ring

lemma bw_split : (along h m κ Z a x).bw =
    bwLine h m κ Z a x-ratioC h m/2/(4*a^3)*heavyQ h m x := by
  simp only [along,entries,upperQ,cell,bwLine,heavyQ,heavy_m,mx,heavy_g]
  ring

lemma awLine_eq : awLine h m κ Z a ((1-t)*y+t*z) =
    (1-t)*awLine h m κ Z a y+t*awLine h m κ Z a z := by
  simp only [awLine,cell,qa,qw,secondM]; ring

lemma bwLine_eq : bwLine h m κ Z a ((1-t)*y+t*z) =
    (1-t)*bwLine h m κ Z a y+t*bwLine h m κ Z a z := by
  simp only [bwLine,cell,qb,qw,secondM]; ring

lemma along_line : 
    (along h m κ Z a ((1-t)*y+t*z)).aa = (1-t)*(along h m κ Z a y).aa+t*(along h m κ Z a z).aa ∧
    (along h m κ Z a ((1-t)*y+t*z)).bb = (1-t)*(along h m κ Z a y).bb+t*(along h m κ Z a z).bb ∧
    (along h m κ Z a ((1-t)*y+t*z)).ww = (1-t)*(along h m κ Z a y).ww+t*(along h m κ Z a z).ww ∧
    (along h m κ Z a ((1-t)*y+t*z)).ff = (1-t)*(along h m κ Z a y).ff+t*(along h m κ Z a z).ff ∧
    (along h m κ Z a ((1-t)*y+t*z)).ab = (1-t)*(along h m κ Z a y).ab+t*(along h m κ Z a z).ab ∧
    (along h m κ Z a ((1-t)*y+t*z)).af = (1-t)*(along h m κ Z a y).af+t*(along h m κ Z a z).af ∧
    (along h m κ Z a ((1-t)*y+t*z)).bf = (1-t)*(along h m κ Z a y).bf+t*(along h m κ Z a z).bf ∧
    (along h m κ Z a ((1-t)*y+t*z)).wf = (1-t)*(along h m κ Z a y).wf+t*(along h m κ Z a z).wf := by
  simp only [along,entries,upperQ,cell,qa,qb,qw,light_d,heavy_d,dg,gg,dj,cross,secondM]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

def Fine (h m κ Z a x : ℝ) : Prop :=
  (along h m κ Z a x).Nonneg ∧ 0 < heavy_g h (h*m/2*x) (secondM h m x) ∧
    0 < light_g m (h*m/2*x) (secondM h m x)

lemma Fine.line (ha : 0 < a) (hr : 0 ≤ ratioC h m) (hy : Fine h m κ Z a y)
    (hz : Fine h m κ Z a z) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Fine h m κ Z a ((1-t)*y+t*z) := by
  obtain ⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩,ah,al⟩ := hy
  obtain ⟨⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩,bh,bl⟩ := hz
  have hs := sub_nonneg.mpr h1
  obtain ⟨c1,c2,c3,c4,c5,c7,c9,c10⟩ :=
    along_line (h := h) (m := m) (κ := κ) (Z := Z) (a := a) (y := y) (z := z) (t := t)
  have hk : 0 ≤ ratioC h m/2/(4*a^3) := by positivity
  have hpos {g k : ℝ} (hg : 0 < g) (hk : 0 < k) : 0 < (1-t)*g+t*k := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs hg.le) (mul_pos h hk)
  refine ⟨⟨by rw [c1]; positivity,by rw [c2]; positivity,by rw [c3]; positivity,
    by rw [c4]; positivity,by rw [c5]; positivity,?_,by rw [c7]; positivity,?_,
    by rw [c9]; positivity,by rw [c10]; positivity⟩,?_,?_⟩
  · have hp := add_nonneg (mul_nonneg hs a6) (mul_nonneg h0 b6)
    rw [aw_split] at hp ⊢
    rw [aw_split,awLine_eq] at *
    linarith only [hp,mul_le_mul_of_nonneg_left (lightQ_line al bl h0 h1) hk]
  · have hp := add_nonneg (mul_nonneg hs a8) (mul_nonneg h0 b8)
    rw [bw_split] at hp ⊢
    rw [bw_split,bwLine_eq] at *
    linarith only [hp,mul_le_mul_of_nonneg_left (heavyQ_line ah bh h0 h1) hk]
  · rw [heavy_line]; exact hpos ah bh
  · rw [light_line]; exact hpos al bl

lemma Fine.between (ha : 0 < a) (hr : 0 ≤ ratioC h m) (hy : Fine h m κ Z a y)
    (hz : Fine h m κ Z a z) (h0 : y ≤ x) (h1 : x ≤ z) : Fine h m κ Z a x := by
  rcases (h0.trans h1).eq_or_lt with he | hl
  · rwa [← le_antisymm h0 (he ▸ h1)]
  have hp := sub_pos.mpr hl
  have ht := hy.line ha hr hz (div_nonneg (sub_nonneg.mpr h0) hp.le)
    ((div_le_one hp).mpr (sub_le_sub_right h1 y))
  convert ht using 1
  field_simp
  ring

end
end Halfspace.Two.Form
