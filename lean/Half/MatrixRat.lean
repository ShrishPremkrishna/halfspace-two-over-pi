import Half.MatrixForm

/-! # Exact evaluation in the finite cases

The tie probabilities follow their three-term recurrence in the
rational numbers. The square roots are rounded up on a decimal grid
and checked by squaring. -/
namespace Halfspace.Two.Form
open Halfspace.G Halfspace.Y Sample Halfspace.Two.Count Real

def central : ℕ → ℚ
  | 0 => 1
  | k+1 => central k*((2*k+1)/(2*k+2))

/-- Tie probabilities at h and h+1 for m lights. -/
def ties (m : ℕ) : ℕ → ℚ × ℚ
  | 0 => (central (m/2),central (m/2)*(m/(m+2)))
  | h+1 =>
    let p := ties m h
    (p.2,(m/2*p.2+(h+1)*p.1)/(m/2+(h+2)))

lemma central_cast (k : ℕ) : (central k:ℝ) = pn (2*k) := by
  rw [pn_even]
  induction k with
  | zero => norm_num [central,tie]
  | succ k ih =>
    rw [central,Rat.cast_mul,ih,tie,tie]
    have ht : ((k:ℝ)+1)*(k+1).centralBinom = 2*(2*k+1)*k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    push_cast
    rw [pow_succ,div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(2*(4:ℝ)^k))*ht

lemma ties_cast {m : ℕ} (hm : 2 ≤ m) (he : Even m) (h : ℕ) :
    ((ties m h).1:ℝ) = tieMass h m ∧ ((ties m h).2:ℝ) = tieMass (h+1) m := by
  have h2 : 2*(m/2) = m := Nat.mul_div_cancel' he.two_dvd
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  induction h with
  | zero =>
    have h0 : (central (m/2):ℝ) = tieMass 0 m := by rw [central_cast,h2,tie_zero he]
    refine ⟨h0,?_⟩
    have hr := ratio_one hm he
    have hq : 0 < tieMass 1 m := tie_pos hm he
    rw [Count.ratio,sub_eq_iff_eq_add,Nat.sub_self,div_eq_iff hq.ne'] at hr
    rw [ties]
    push_cast
    rw [h0,hr]
    field_simp
    ring
  | succ h ih =>
    refine ⟨ih.2,?_⟩
    rw [ties]
    push_cast
    rw [ih.1,ih.2,div_eq_iff (by positivity)]
    linarith only [recurrence h (show 0 < m by omega)]

def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0,s => s
  | f+1,s => let t := (s+n/s)/2; if t < s then newton n f t else s

def rootUp (q : ℚ) : ℚ :=
  let n := (q.num*10^16/q.den).toNat+1
  (newton n 200 (2^(Nat.log2 n/2+1))+1 : ℕ)/10^8

def lengthUp : ℚ := 636619772368/10^12

lemma lengthUp_gt : 2/π < (lengthUp:ℝ) := by
  rw [div_lt_iff₀ pi_pos]
  have := pi_gt_d20
  norm_num [lengthUp]
  linarith

/-- The input of the scalar test, with a common tangent length. -/
structure Input where
  h : ℚ
  m : ℚ
  p : ℚ
  x : ℚ
  D : ℚ
  Z : ℚ

def input (h m : ℕ) : Input :=
  let s := ties m (h-1)
  let x := s.1/s.2-1
  let d : ℚ := 4*h+m
  ⟨h,m,s.2,x,rootUp (x^2*(h*m/d)/2),rootUp ((d+1/2)*lengthUp/s.2^2)⟩

namespace Input
variable (i : Input)
def T := i.h*i.m/2*i.x
def U := let M := i.m/2; (i.h*M*(M-1)+(M+2-(M-1)*(M-1+2*i.h))*i.T)/3
def a := 1+6/(4*i.h+i.m)
def quad := entries i.h i.m i.x i.T i.U i.a i.D i.Z

abbrev Ready : Prop :=
  0 < heavy_g i.h i.T i.U ∧ 0 < light_g i.m i.T i.U ∧ 0 ≤ i.D ∧
  i.x^2*(i.h*i.m/(4*i.h+i.m)) ≤ 2*i.D^2 ∧ 0 ≤ i.Z ∧
  (4*i.h+i.m+1/2)*lengthUp ≤ (i.p*i.Z)^2

def full : Bool := decide i.Ready && decide i.quad.Nonneg
def split (c : ℚ) : Bool :=
  decide i.Ready && decide (i.quad.Strip 0 c) && decide (i.quad.Strip c 1)
def lower (c : ℚ) : Bool := decide i.Ready && decide (i.quad.Strip 0 c)
end Input

def Quad.cast (E : Quad ℚ) : Quad ℝ :=
  ⟨E.aa,E.bb,E.ww,E.ff,E.ab,E.aw,E.af,E.bw,E.bf,E.wf⟩

lemma cast_entries (h m x T U a D Z : ℚ) :
    (entries h m x T U a D Z).cast = entries (h:ℝ) m x T U a D Z := by
  simp only [Quad.cast,entries,cell,upperQ,qa,qb,qw,cross,light_d,heavy_d,light_m,heavy_m,
    dg,mx,gg,dj,pr,ratioC]
  push_cast
  rfl

lemma cast_edge {e j k f v w : ℚ} (he : Edge e j k f v w) :
    Edge (e:ℝ) j k f v w := by
  unfold Edge mix at *
  exact_mod_cast he

lemma Quad.Strip.cast {E : Quad ℚ} {v w : ℚ} (he : E.Strip v w) : E.cast.Strip v w :=
  ⟨cast_edge he.1,cast_edge he.2.1,cast_edge he.2.2.1,cast_edge he.2.2.2.1,
    cast_edge he.2.2.2.2.1,cast_edge he.2.2.2.2.2⟩

lemma Quad.Nonneg.cast {E : Quad ℚ} (he : E.Nonneg) : E.cast.Nonneg := by
  unfold Quad.Nonneg Quad.cast at *
  dsimp only
  exact_mod_cast he

section Sound
variable {h m : ℕ}

lemma input_p (hh : 1 ≤ h) (hm : 2 ≤ m) (he : Even m) :
    ((input h m).p:ℝ) = tieMass h m := by
  have ht := (ties_cast hm he (h-1)).2
  rwa [Nat.sub_add_cancel hh] at ht

lemma input_x (hh : 1 ≤ h) (hm : 2 ≤ m) (he : Even m) :
    ((input h m).x:ℝ) = Count.ratio h m := by
  have ht := ties_cast hm he (h-1)
  rw [Nat.sub_add_cancel hh] at ht
  rw [Count.ratio,← ht.1,← ht.2]
  simp only [input]
  push_cast
  rfl

lemma input_T (hh : 1 ≤ h) (hm : 2 ≤ m) (he : Even m) :
    ((input h m).T:ℝ) = t₁ h m := by
  rw [Input.T,t₁,← input_x hh hm he]
  push_cast
  rfl

lemma input_U (hh : 1 ≤ h) (hm : 2 ≤ m) (he : Even m) :
    ((input h m).U:ℝ) = t₂ h m := by
  rw [Input.U,t₂,← input_T hh hm he]
  push_cast
  rfl

lemma input_quad (hh : 1 ≤ h) (hm : 2 ≤ m) (he : Even m) :
    (input h m).quad.cast = entries (h:ℝ) m (Count.ratio h m) (t₁ h m) (t₂ h m)
      ((input h m).a:ℝ) ((input h m).D:ℝ) ((input h m).Z:ℝ) := by
  rw [Input.quad,cast_entries,input_x hh hm he,input_T hh hm he,input_U hh hm he]
  rfl

lemma input_a (h m : ℕ) : 0 < ((input h m).a:ℝ) := by
  have : (0:ℚ) < (input h m).a := by
    change (0:ℚ) < 1+6/(4*(h:ℚ)+(m:ℚ))
    positivity
  exact_mod_cast this

lemma check (hh : 1 ≤ h) (hm : 2 ≤ m) (he : Even m) {cap : ℝ}
    (hr : (input h m).Ready)
    (ht : Meets h m (Count.ratio h m) (t₁ h m) (t₂ h m) (input h m).a (input h m).D
      (input h m).Z cap) :
    Check h m (input h m).a (input h m).D (input h m).Z cap := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hr
  have hT := input_T hh hm he
  have hU := input_U hh hm he
  have hx := input_x hh hm he
  have hp := input_p hh hm he
  refine ⟨?_,?_,input_a h m,by exact_mod_cast h3,?_,?_,ht⟩
  · have hg : (0:ℝ) < heavy_g (h:ℝ) (input h m).T (input h m).U := by
      have hg : (0:ℝ) < (heavy_g (h:ℚ) (input h m).T (input h m).U : ℚ) := by exact_mod_cast h1
      simp only [heavy_g,gg,dj,pr] at hg ⊢
      push_cast at hg
      exact hg
    rw [hT,hU] at hg
    exact hg
  · have hg : (0:ℝ) < light_g (m:ℝ) (input h m).T (input h m).U := by
      have hg : (0:ℝ) < (light_g (m:ℚ) (input h m).T (input h m).U : ℚ) := by exact_mod_cast h2
      simp only [light_g,gg,dj,pr] at hg ⊢
      push_cast at hg
      exact hg
    rw [hT,hU] at hg
    exact hg
  · rw [← hx]
    have ht : (input h m).x^2*((h:ℚ)*m/(4*h+m)) ≤ 2*(input h m).D^2 := h4
    have hs := (Rat.cast_le (K := ℝ)).mpr ht
    push_cast at hs
    exact hs
  · rw [← hp]
    have h0 : 0 < ((input h m).p:ℝ) := hp ▸ tie_pos hm he
    have hq : (4*(h:ℝ)+m+1/2)*lengthUp ≤ ((input h m).p*(input h m).Z)^2 := by
      have ht : (4*(h:ℚ)+m+1/2)*lengthUp ≤ ((input h m).p*(input h m).Z)^2 := h6
      have hs := (Rat.cast_le (K := ℝ)).mpr ht
      push_cast at hs
      exact hs
    have hz : (0:ℝ) ≤ (input h m).Z := by exact_mod_cast h5
    apply (sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left lengthUp_gt
      (show (0:ℝ) < 4*h+m+1/2 by positivity))).trans_le
    exact sqrt_le_iff.mpr ⟨by positivity,hq⟩

theorem full_win (hh : 2 ≤ h) (hm : 2 ≤ m) (he : Even m) {r : ℝ} (hr : r ≤ 0.7)
    (hc : (input h m).full = true) : MixedAt h m r := by
  have h1 : 1 ≤ h := by omega
  rw [Input.full,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hc
  have hq := hc.2.cast
  rw [input_quad h1 hm he] at hq
  intro q
  exact (check h1 hm he hc.1 (meets_of_nonneg (input_a h m).ne' hq)).win hh hm he hr

theorem split_win (hh : 2 ≤ h) (hm : 2 ≤ m) (he : Even m) {r : ℝ} (hr : r ≤ 0.7) {c : ℚ}
    (h0 : 0 < c) (h2 : c < 1) (hc : (input h m).split c = true) : MixedAt h m r := by
  have h1 : 1 ≤ h := by omega
  simp only [Input.split,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hq := hc.1.2.cast
  have hs := hc.2.cast
  rw [input_quad h1 hm he] at hq hs
  rw [Rat.cast_zero] at hq
  rw [Rat.cast_one] at hs
  intro q
  exact (check h1 hm he hc.1.1 (meets_of_strips (input_a h m).ne' (by exact_mod_cast h0)
    (by exact_mod_cast h2) hq hs)).win hh hm he hr

lemma lower_check (hh : 1 ≤ h) (hm : 2 ≤ m) (he : Even m) {c : ℚ}
    (h0 : 0 < c) (hc : (input h m).lower c = true) :
    Check h m (input h m).a (input h m).D (input h m).Z c := by
  simp only [Input.lower,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hq := hc.2.cast
  rw [input_quad hh hm he] at hq
  rw [Rat.cast_zero] at hq
  exact check hh hm he hc.1 (meets_of_strip (input_a h m).ne' (by exact_mod_cast h0) hq)

end Sound
end Halfspace.Two.Form
