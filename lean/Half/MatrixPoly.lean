import Half.MatrixForm
import Half.LonePoly

/-! # The entries at a rational value of the tie ratio

With M pairs of lights and the ratio p/q, the ten entries become
polynomial fractions. The numerators are generic, for evaluation as
packed polynomials and on the reals. -/
namespace Halfspace.Two.Form
open Sample Real

section Generic
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] (l : ℕ → R) (M h p q : R)

def vS := (M-l 1)*q+(M+l 2-(M-l 1)*(M-l 1+l 2*h))*p
def vfl := l 3*(M-l 1)*q-l 12*M*h*p+l 4*h*vS l M h p q
def vll := l 3*M*p-vS l M h p q
def vgl := (M-l 1)*(l 2*M-l 3)*q+vfl l M h p q
def vlh := l 3*h*p-vS l M h p q
def vfh := l 3*(h-l 2)*q-l 6*(h-l 1)*M*p+M*vS l M h p q
def vz := q-M*p
def vgh := (h-l 2)*(h-l 3)*vz M p q+vfh l M h p q
def va := l 2*M*q-l 2*h*p
def vb := h*q-M*p
def vw := (M+l 2*h)*p
def vaa := (l 2*M-l 3)*(l 12*M^3*q-l 24*M^2*h*p+l 4*h*vS l M h p q)+
  l 3*(l 2*M-l 1)^2*(l 2*M-l 3)*q+l 3*(l 2*M-l 1)*vfl l M h p q-
  l 3*(l 2*M-l 3)*q-(l 2*M-l 3)*vfl l M h p q
def vbase := l 3*h^3*q-l 6*h^2*M*p+M*vS l M h p q+l 6*(h-l 1)^2*vz M p q-
  vfh l M h p q-l 6*vz M p q
def vbb := (h-l 3)*vbase l M h p q+l 3*(h-l 1)*vfh l M h p q
def vab := l 6*M*h*q-l 6*M^2*p-l 6*h^2*p+l 2*vS l M h p q+
  l 12*(M-l 1)*(h-l 1)*p+l 4*vS l M h p q-l 12*p
def vaw := (M+l 2*h)*(vgl l M h p q*(M-l 1)*(l 18*M^2*p-l 6*vS l M h p q+
  l 12*vll l M h p q)+l 16*h*(vll l M h p q)^2*(l 2*M-l 3))
def vbw := (M+l 2*h)*((h-l 2)*vgh l M h p q*(l 9*h^2*p-l 3*vS l M h p q+
  l 6*vlh l M h p q)+l 4*M*(vlh l M h p q)^2*(h-l 3))
def vbw₃ := (M+l 2*h)*(vz M p q*(l 9*h^2*p-l 3*vS l M h p q+
  l 6*vlh l M h p q)+l 4*M*(vlh l M h p q)^2)

def vd := l 2*(M+l 2*h)
def vloss (d : R) := l 8*(l 2*d+l 1)*((d-l 1)*(d-l 3)-l 3*h)
def vtop (d : R) := (l 4*(l 2*d+l 1)^2+l 1)*(d-l 1)*(d-l 3)

/-- Numerator of a cell with first moment pn/(pd*q), second moment
un/(pd*um*q) and drift coefficient dn/240. -/
def numer (d td tn dn pn pd un um j : R) :=
  (l 960*(d*td-tn)*q+l 1920*h*p*td-td*dn*(l 2+j)*p)*(d+l 6)^3*(pd*um)+
  l 360*d*(d+l 6)^2*td*(pn*um)-l 240*d^3*td*un

/-- The cells and the two positive denominators, in the order of `Quad`. -/
def nums (three : Bool) (dn : R) (i : ℕ) : R :=
  let d := vd l M h
  let c := numer l h p q d (vloss l h d) (vtop l d) dn
  let n := l 2*M-l 1
  let s := h-l 1
  let a := va l M h p q
  let b := vb M h p q
  let w := vw l M h p
  match i with
  | 0 => c (l 2*a) n (vaa l M h p q) (l 3*M*n*(l 2*M-l 3)) (l 0)
  | 1 => if three then c (l 2*b) s (vbase l M h p q) (l 3*h*s) (l 0) else
      c (l 2*b) s (vbb l M h p q) (l 3*h*s*(h-l 3)) (l 0)
  | 2 => c (l 2*w) (l 1) ((M+l 2*h)^2*vS l M h p q) (l 3*M*h) (l 2)
  | 3 => c (l 2*q) (l 1) q (l 1) (l 0)
  | 4 => c (a*s+b*n) (n*s) (vab l M h p q) (l 3) (l 0)
  | 5 => c (a+w*n) n (vaw l M h p q) (l 9*M*(M-l 1)*vgl l M h p q) (l 1)
  | 6 => c (a+n*q) n a (l 1) (l 0)
  | 7 => if three then c (b+w*s) s (vbw₃ l M h p q) (l 27*vz M p q) (l 1) else
      c (b+w*s) s (vbw l M h p q) (l 9*h*(h-l 2)*vgh l M h p q) (l 1)
  | 8 => c (b+s*q) s b (l 1) (l 0)
  | 9 => c (w+q) (l 1) w (l 1) (l 1)
  | 10 => vgl l M h p q-l 1
  | _ => if three then vz M p q-l 1 else vgh l M h p q-l 1

end Generic

noncomputable section
variable {M h p q : ℝ}

/-- Fourth-order moment as a function of the tie ratio. -/
def secondM (h m x : ℝ) :=
  let M := m/2
  (h*M*(M-1)+(M+2-(M-1)*(M-1+2*h))*(h*m/2*x))/3

abbrev c : ℕ → ℝ := Nat.cast

lemma second_eq (hq : q ≠ 0) :
    secondM h (2*M) (p/q) = h*M*vS c M h p q/(3*q) := by
  simp only [secondM,vS,c]
  push_cast
  field_simp

lemma first_eq : h*(2*M)/2*(p/q) = h*M*p/q := by ring

section Cells
variable (hM : 3 ≤ M) (hh : 2 ≤ h) (hq : 0 < q)
include hM hh hq

lemma ne_all : M ≠ 0 ∧ h ≠ 0 ∧ q ≠ 0 ∧ 2*M-1 ≠ 0 ∧ 2*M-2 ≠ 0 ∧ 2*M-3 ≠ 0 ∧ h-1 ≠ 0 ∧ M-1 ≠ 0 := by
  refine ⟨?_,?_,hq.ne',?_,?_,?_,?_,?_⟩ <;> apply ne_of_gt <;> linarith

lemma light_g_eq : light_g (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q)) =
    2*vgl c M h p q/((M-1)*(2*M-1)*(2*M-3)*q) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  simp only [light_g,gg,dj,pr,vgl,vfl,c]
  generalize vS (Nat.cast : ℕ → ℝ) M h p q = S
  push_cast
  field_simp
  ring

lemma heavy_g_eq (h3 : 3 < h) : heavy_g h (h*M*p/q) (h*M*vS c M h p q/(3*q)) =
    2*vgh c M h p q/((h-1)*(h-2)*(h-3)*q) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  have hn : h-3 ≠ 0 := by apply ne_of_gt; linarith
  have hn' : h-2 ≠ 0 := by apply ne_of_gt; linarith
  simp only [heavy_g,gg,dj,pr,vgh,vfh,vz,c]
  generalize vS (Nat.cast : ℕ → ℝ) M h p q = S
  push_cast
  field_simp
  ring

lemma aa_eq : (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).aa =
    vaa c M h p q/((2*M-1)*(3*M*(2*M-1)*(2*M-3))*q) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  simp only [upperQ,qa,light_d,gg,dg,dj,pr,vaa,vfl,c]
  generalize vS (Nat.cast : ℕ → ℝ) M h p q = S
  push_cast
  field_simp
  ring

lemma bb_eq (hn : 3 < h) : (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).bb =
    vbb c M h p q/((h-1)*(3*h*(h-1)*(h-3))*q) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  have hn : h-3 ≠ 0 := by apply ne_of_gt; linarith
  have hn' : h-2 ≠ 0 := by apply ne_of_gt; linarith
  simp only [upperQ,qb,heavy_d,gg,dg,dj,pr,vbb,vbase,vfh,vz,c]
  generalize vS (Nat.cast : ℕ → ℝ) M h p q = S
  push_cast
  field_simp
  ring

omit hh in
lemma bb_three (he : h = 3) : (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).bb =
    vbase c M h p q/((h-1)*(3*h*(h-1))*q) := by
  subst he
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM (by norm_num : (2:ℝ) ≤ 3) hq
  simp only [upperQ,qb,heavy_d,gg,dg,dj,pr,vbase,vfh,vz,c]
  generalize vS (Nat.cast : ℕ → ℝ) M 3 p q = S
  norm_num
  field_simp
  ring

lemma ww_eq : (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).ww =
    (M+c 2*h)^2*vS c M h p q/(1*(3*M*h)*q) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  simp only [upperQ,qw,ratioC,c]
  generalize vS (Nat.cast : ℕ → ℝ) M h p q = S
  push_cast
  field_simp
  ring

lemma ab_eq : (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).ab =
    vab c M h p q/((2*M-1)*(h-1)*3*q) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  simp only [upperQ,qa,qb,cross,pr,vab,c]
  generalize vS (Nat.cast : ℕ → ℝ) M h p q = S
  push_cast
  field_simp
  ring

lemma qa_eq : qa (2*M) (h*M*p/q) = va c M h p q/((2*M-1)*q) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  simp only [qa,pr,va,c]
  push_cast
  field_simp
  ring

lemma qb_eq : qb h (h*M*p/q) = vb M h p q/((h-1)*q) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  simp only [qb,pr,vb]
  field_simp
  ring

lemma qw_eq : qw h (2*M) (h*M*p/q) = vw c M h p/q := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  simp only [qw,ratioC,vw,c]
  push_cast
  field_simp
  ring

lemma aw_eq (hg : 0 < vgl c M h p q) :
    (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).aw =
    vaw c M h p q/((2*M-1)*(9*M*(M-1)*vgl c M h p q)*q) := by
  have hl := light_g_eq (p := p) hM hh hq
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  have hg' := hg.ne'
  rw [light_g] at hl
  simp only [upperQ,qa,qw,light_m,mx]
  rw [hl]
  simp only [ratioC,pr,vaw,vll,c]
  simp only [c] at hg'
  generalize vgl (Nat.cast : ℕ → ℝ) M h p q = g at *
  generalize vS (Nat.cast : ℕ → ℝ) M h p q = S
  push_cast
  field_simp
  ring

lemma bw_eq (hn : 3 < h) (hg : 0 < vgh c M h p q) :
    (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).bw =
    vbw c M h p q/((h-1)*(9*h*(h-2)*vgh c M h p q)*q) := by
  have hl := heavy_g_eq (p := p) hM hh hq hn
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM hh hq
  have hn : h-3 ≠ 0 := by apply ne_of_gt; linarith
  have hn' : h-2 ≠ 0 := by apply ne_of_gt; linarith
  have hg' := hg.ne'
  rw [heavy_g] at hl
  simp only [upperQ,qb,qw,heavy_m,mx]
  rw [hl]
  simp only [ratioC,pr,vbw,vlh,c]
  simp only [c] at hg'
  generalize vgh (Nat.cast : ℕ → ℝ) M h p q = g at *
  generalize vS (Nat.cast : ℕ → ℝ) M h p q = S
  push_cast
  field_simp
  ring

omit hh in
lemma heavy_g_three (he : h = 3) :
    heavy_g h (h*M*p/q) (h*M*vS c M h p q/(3*q)) = vz M p q/q := by
  subst he
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM (by norm_num : (2:ℝ) ≤ 3) hq
  simp only [heavy_g,gg,dj,pr,vz]
  norm_num
  field_simp
  ring

omit hh in
lemma bw_three (he : h = 3) (hg : 0 < vz M p q) :
    (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).bw =
    vbw₃ c M h p q/((h-1)*(27*vz M p q)*q) := by
  have hl := heavy_g_three (p := p) hM hq he
  subst he
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ne_all hM (by norm_num : (2:ℝ) ≤ 3) hq
  have hg' := hg.ne'
  rw [heavy_g] at hl
  simp only [upperQ,qb,qw,heavy_m,mx]
  rw [hl]
  simp only [ratioC,pr,vbw₃,vlh,c]
  generalize vz M p q = g at *
  generalize vS (Nat.cast : ℕ → ℝ) M 3 p q = S
  push_cast
  field_simp
  ring

end Cells

lemma target_eq (hd : 4*h+6 ≤ 2*(M+2*h)) (hh : 2 ≤ h) :
    let d := 2*(M+2*h)
    Count.target h d = vtop c d/vloss c h d := by
  intro d
  have hp := Count.loss_pos hh hd
  have h1 : 0 < d-1 := by linarith
  have h2 : 0 < d-3 := by linarith
  have hl : Count.loss h d = ((d-1)*(d-3)-3*h)/((d-1)*(d-3)) := by
    rw [Count.loss]; field_simp
  have hn : (d-1)*(d-3)-3*h ≠ 0 := by
    intro hz; rw [hl,hz,zero_div] at hp; exact lt_irrefl _ hp
  have hd' : 2*d+1 ≠ 0 := by apply ne_of_gt; linarith
  rw [Count.target,hl]
  simp only [vtop,vloss,c]
  push_cast
  rw [show 16*d+8=8*(2*d+1) by ring]
  field_simp
  ring

lemma loss_nn (hd : 4*h+6 ≤ 2*(M+2*h)) (hh : 2 ≤ h) :
    0 < vloss c h (2*(M+2*h)) := by
  have hp := Count.loss_pos hh hd
  have h1 : 0 < 2*(M+2*h)-1 := by linarith
  have h2 : 0 < 2*(M+2*h)-3 := by linarith
  rw [Count.loss,sub_pos,div_lt_one (by positivity)] at hp
  simp only [vloss,c]
  push_cast
  exact mul_pos (mul_pos (by norm_num) (by linarith)) (sub_pos.mpr hp)

lemma cell_nonneg {d td tn dn pn pd un um j P u : ℝ} (hd : 0 < d) (ht : 0 < td)
    (hq : 0 < q) (hp : 0 < pd) (hu : 0 < um) (hP : P = pn/(pd*q)) (hU : u = un/(pd*um*q))
    (hn : 0 ≤ numer c h p q d td tn dn pn pd un um j) :
    0 ≤ cell (d+2*h*(p/q)-tn/td) (1+6/d) (dn/240*(p/q)) P u j := by
  have he : 1+6/d = (d+6)/d := by field_simp
  have h6 : d+6 ≠ 0 := by positivity
  have ht : cell (d+2*h*(p/q)-tn/td) (1+6/d) (dn/240*(p/q)) P u j =
      numer c h p q d td tn dn pn pd un um j/(960*td*(d+6)^3*(pd*um)*q) := by
    rw [he,hP,hU]
    simp only [cell,numer,c]
    push_cast
    field_simp
    ring
  rw [ht]
  exact div_nonneg hn (by positivity)

end
end Halfspace.Two.Form
