import Half.MatrixTest

/-! # Entries of the homogenized scalar test

The definitions are generic, so that the finite cases can be evaluated
in the rational numbers. The four energies sum to one. A nonnegative
matrix suffices on the full simplex, and the values at the vertices of
a truncated simplex suffice between two bounds on the group energy. -/
namespace Halfspace.Two.Form
open Sample Real

section Generic
variable {K : Type*} [Field K]

def pr (n : K) := n*(n-1)
def dj (n D F : K) := 12*(F-D)/(pr n*(n-2)*(n-3))
def gg (n D F : K) := 4*D/pr n+2*dj n D F
def dg (n D F : K) := 4*D/pr n+dj n D F-4*F/(pr n)^2-gg n D F/n
def mx (n G D F L : K) := 4*L/pr n+(4*G*L/(pr n*(n-2)))^2/(4*gg n D F)

/-- Symmetric coefficients for the light, heavy, group and free energies. -/
structure Quad (K : Type*) where
  aa : K
  bb : K
  ww : K
  ff : K
  ab : K
  aw : K
  af : K
  bw : K
  bf : K
  wf : K

def Quad.form (E : Quad K) (A B W F : K) :=
  E.aa*A^2+E.bb*B^2+E.ww*W^2+E.ff*F^2+
    2*(E.ab*(A*B)+E.aw*(A*W)+E.af*(A*F)+E.bw*(B*W)+E.bf*(B*F)+E.wf*(W*F))

def ratioC (h m : K) := (4*h+m)/(m*h)
def qa (m T : K) := 1+(m-4*T)/pr m
def qb (h T : K) := 1+(h-T)/pr h
def qw (h m T : K) := T*ratioC h m
def light_g (m T U : K) := gg m (m/2) ((m/2)^2-2*m*T+4*U)
def heavy_g (h T U : K) := gg h ((h-T)/2) ((h^2-2*h*T+U)/4)
def light_d (m T U : K) := dg m (m/2) ((m/2)^2-2*m*T+4*U)
def heavy_d (h T U : K) := dg h ((h-T)/2) ((h^2-2*h*T+U)/4)
def light_m (m T U : K) := mx m 4 (m/2) ((m/2)^2-2*m*T+4*U) (2*m*T-4*U)
def heavy_m (h T U : K) := mx h (-2) ((h-T)/2) ((h^2-2*h*T+U)/4) (h*T-U)
def cross (h m T U : K) := 4*(T*(m-2)/(pr m*h)+2*(U-T)/(pr m*pr h))

def upperQ (h m T U : K) : Quad K where
  aa := qa m T^2+(4/pr m)^2*(U-T^2)+light_d m T U
  bb := qb h T^2+(1/pr h)^2*(U-T^2)+heavy_d h T U
  ww := qw h m T^2+ratioC h m^2*(U-T^2)
  ff := 1
  ab := qa m T*qb h T+4/pr m*(1/pr h)*(U-T^2)+cross h m T U
  aw := qa m T*qw h m T-4/pr m*ratioC h m*(U-T^2)+light_m m T U*ratioC h m/2
  af := qa m T
  bw := qb h T*qw h m T-1/pr h*ratioC h m*(U-T^2)+heavy_m h T U*ratioC h m/2
  bf := qb h T
  wf := qw h m T

/-- One entry, with p the sum of two first moments, u the entry of the
second moment and j the number of group indices. -/
def cell (c a D p u j : K) := c+3*p/(8*a)-u/(4*a^3)-D*(2+j)/4

def entries (h m x T U a D Z : K) : Quad K :=
  let c := 4*h+m+2*h*x-Z
  let u := upperQ h m T U
  { aa := cell c a D (2*qa m T) u.aa 0
    bb := cell c a D (2*qb h T) u.bb 0
    ww := cell c a D (2*qw h m T) u.ww 2
    ff := cell c a D 2 u.ff 0
    ab := cell c a D (qa m T+qb h T) u.ab 0
    aw := cell c a D (qa m T+qw h m T) u.aw 1
    af := cell c a D (qa m T+1) u.af 0
    bw := cell c a D (qb h T+qw h m T) u.bw 1
    bf := cell c a D (qb h T+1) u.bf 0
    wf := cell c a D (qw h m T+1) u.wf 1 }

/-- Bilinear value at two points on the edges from j and k to the group vertex. -/
def mix (e jw kw ww s t : K) := (1-s)*(1-t)*e+s*(1-t)*kw+(1-s)*t*jw+s*t*ww

end Generic

section Test
variable {K : Type*} [Field K] [LE K]

abbrev Edge (e jw kw ww v w : K) : Prop :=
  0 ≤ mix e jw kw ww v v ∧ 0 ≤ mix e jw kw ww v w ∧
  0 ≤ mix e jw kw ww w v ∧ 0 ≤ mix e jw kw ww w w

abbrev Quad.Strip (E : Quad K) (v w : K) : Prop :=
  Edge E.aa E.aw E.aw E.ww v w ∧ Edge E.bb E.bw E.bw E.ww v w ∧
  Edge E.ff E.wf E.wf E.ww v w ∧ Edge E.ab E.aw E.bw E.ww v w ∧
  Edge E.af E.aw E.wf E.ww v w ∧ Edge E.bf E.bw E.wf E.ww v w

abbrev Quad.Nonneg (E : Quad K) : Prop :=
  0 ≤ E.aa ∧ 0 ≤ E.bb ∧ 0 ≤ E.ww ∧ 0 ≤ E.ff ∧ 0 ≤ E.ab ∧
  0 ≤ E.aw ∧ 0 ≤ E.af ∧ 0 ≤ E.bw ∧ 0 ≤ E.bf ∧ 0 ≤ E.wf

end Test

noncomputable section
variable {h m x T U a D Z v w : ℝ} {E : Quad ℝ}

lemma upper_form (A B W F : ℝ) :
    upper h m T U A B (ratioC h m*W) F = (upperQ h m T U).form A B W F := by
  simp only [upper,Quad.form,upperQ,mh,ml,qa,qb,qw,coupled,cross,light_d,heavy_d,light_m,heavy_m,
    Data.diag,Data.mix,Data.g,Data.disjoint,Sample.heavy,Sample.light,Marked.four,pairs,dg,mx,gg,dj,pr]
  ring

lemma lower_form (A B W F : ℝ) :
    lower h m T A B (ratioC h m*W) F = qa m T*A+qb h T*B+qw h m T*W+F := by
  simp only [lower,mh,ml,qa,qb,qw,pairs,pr]
  ring

lemma entries_form (ha : a ≠ 0) {A B W F : ℝ} (hs : A+B+W+F = 1) :
    (entries h m x T U a D Z).form A B W F =
      4*h+m+2*h*x + (3*a^2*lower h m T A B (ratioC h m*W) F
        - upper h m T U A B (ratioC h m*W) F)/(4*a^3) - D*(1+W)/2-Z := by
  rw [upper_form,lower_form]
  generalize hu : upperQ h m T U = u
  simp only [entries,hu,Quad.form,cell]
  generalize qa m T = q₁
  generalize qb h T = q₂
  generalize qw h m T = q₃
  have hk : 3*a^2/(4*a^3) = 3/(4*a) := by field_simp
  have hf : F = 1-A-B-W := by linarith
  have hr (p q : ℝ) : (3*a^2*p-q)/(4*a^3) = 3/(4*a)*p-q/(4*a^3) := by
    rw [sub_div,← hk]; ring
  rw [hr,hf]
  have hg : 3/(8*a) = 3/(4*a)/2 := by field_simp; norm_num
  have hi (p : ℝ) : 3*p/(8*a) = 3/(4*a)/2*p := by rw [← hg]; ring
  simp only [hi]
  ring

lemma Quad.Nonneg.form (he : E.Nonneg) {A B W F : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : 0 ≤ W) (hF : 0 ≤ F) : 0 ≤ E.form A B W F := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := he
  unfold Quad.form
  positivity

lemma meets_of_form {cap : ℝ} (ha : a ≠ 0)
    (hf : ∀ A B W F : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ W → 0 ≤ F → A+B+W+F = 1 → W ≤ cap →
      0 ≤ (entries h m x T U a D Z).form A B W F) : Meets h m x T U a D Z cap := by
  intro A B W F hA hB hW hF hs hc
  have ht := hf A B W F hA hB hW hF hs hc
  rw [entries_form ha hs] at ht
  dsimp only
  change Z ≤ 4*h+m+2*h*x + (3*a^2*lower h m T A B (ratioC h m*W) F
        - upper h m T U A B (ratioC h m*W) F)/(4*a^3) - D*(1+W)/2
  linarith only [ht]

lemma meets_of_nonneg {cap : ℝ} (ha : a ≠ 0) (he : (entries h m x T U a D Z).Nonneg) :
    Meets h m x T U a D Z cap :=
  meets_of_form ha fun _ _ _ _ hA hB hW hF _ _ => he.form hA hB hW hF

lemma mix_between {e j k f W : ℝ} (hv : v < w) (h0 : v ≤ W) (h1 : W ≤ w)
    (he : Edge e j k f v w) : 0 ≤ mix e j k f W W := by
  obtain ⟨h11,h12,h21,h22⟩ := he
  apply nonneg_of_mul_nonneg_right (a := (w-v)^2) _ (pow_pos (sub_pos.mpr hv) 2)
  have ha := sub_nonneg.mpr h0
  have hb := sub_nonneg.mpr h1
  have ht : (w-v)^2*mix e j k f W W = (w-W)^2*mix e j k f v v +
      (w-W)*(W-v)*(mix e j k f v w+mix e j k f w v)+(W-v)^2*mix e j k f w w := by
    unfold mix; ring
  rw [ht]
  positivity

lemma Quad.Strip.form (hv : v < w) (he : E.Strip v w) {A B W F : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hs : A+B+W+F = 1) (h0 : v ≤ W) (h1 : W ≤ w) :
    0 ≤ E.form A B W F := by
  obtain ⟨haa,hbb,hff,hab,haf,hbf⟩ := he
  replace haa := mix_between hv h0 h1 haa
  replace hbb := mix_between hv h0 h1 hbb
  replace hff := mix_between hv h0 h1 hff
  replace hab := mix_between hv h0 h1 hab
  replace haf := mix_between hv h0 h1 haf
  replace hbf := mix_between hv h0 h1 hbf
  by_cases hW : W = 1
  · have hA' : A = 0 := by linarith
    have hB' : B = 0 := by linarith
    have hF' : F = 0 := by linarith
    subst hW hA' hB' hF'
    unfold mix at haa
    unfold Quad.form
    linarith only [haa]
  have hp : 0 < (1-W)^2 := pow_pos (by rcases lt_or_gt_of_ne hW with h | h <;> linarith) 2
  apply nonneg_of_mul_nonneg_right (a := (1-W)^2) _ hp
  have ht : (1-W)^2*E.form A B W F =
      A^2*mix E.aa E.aw E.aw E.ww W W+B^2*mix E.bb E.bw E.bw E.ww W W+
      F^2*mix E.ff E.wf E.wf E.ww W W+2*(A*B*mix E.ab E.aw E.bw E.ww W W+
      A*F*mix E.af E.aw E.wf E.ww W W+B*F*mix E.bf E.bw E.wf E.ww W W) := by
    rw [show W = 1-A-B-F by linarith]
    unfold mix Quad.form
    ring
  rw [ht]
  positivity

lemma meets_of_strip {cap : ℝ} (ha : a ≠ 0) (hc : 0 < cap)
    (he : (entries h m x T U a D Z).Strip 0 cap) : Meets h m x T U a D Z cap :=
  meets_of_form ha fun _ _ _ _ hA hB hW hF hs hw => he.form hc hA hB hF hs hW hw

lemma meets_of_strips {cap : ℝ} (ha : a ≠ 0) (hc : 0 < cap) (hc' : cap < 1)
    (he : (entries h m x T U a D Z).Strip 0 cap)
    (he' : (entries h m x T U a D Z).Strip cap 1) : Meets h m x T U a D Z 1 := by
  apply meets_of_form ha
  intro A B W F hA hB hW hF hs hw
  rcases le_total W cap with h | h
  · exact he.form hc hA hB hF hs hW h
  · exact he'.form hc' hA hB hF hs h hw

end
end Halfspace.Two.Form
