import Half.EventMatch
import Half.Geometry

/-! # Projection onto the kept space -/
namespace Halfspace.Two.Event
open Real Finset G
noncomputable section
variable {i j k q : ℕ}

abbrev Vec (i j k q : ℕ) := Fin (i+j+k+q) → ℝ

def cat (u : Fin i → ℝ) (v : Fin j → ℝ) (w : Fin k → ℝ) (b : Fin q → ℝ) :
    Vec i j k q := Fin.append (Fin.append (Fin.append u v) w) b

def grp (i j k q : ℕ) (a b c : ℝ) : Vec i j k q :=
  cat (fun _ => a) (fun _ => b) (fun _ => c) 0

def sample (x : Cube i) (y : Cube j) (z : Cube k) (d : Cube q) : Cube (i+j+k+q) :=
  Y.join finSumFinEquiv (triple x y z,d)

lemma lin_cat (u : Fin i → ℝ) (v : Fin j → ℝ) (w : Fin k → ℝ) (b : Fin q → ℝ)
    (x : Cube i) (y : Cube j) (z : Cube k) (d : Cube q) :
    lin (cat u v w b) (sample x y z d) = lin u x + lin v y + lin w z + lin b d := by
  simp only [cat,sample,lin_split,lin_triple,front_append,back_append]

lemma lin_grp (a b c : ℝ) (x : Cube i) (y : Cube j) (z : Cube k) (d : Cube q) :
    lin (grp i j k q a b c) (sample x y z d) = a*total x+b*total y+c*total z := by
  rw [grp,lin_cat,lin_zero,add_zero]
  simp only [total,lin,one_mul,mul_sum]

def first (u : Vec i j k q) := front i (front (i+j) (front (i+j+k) u))
def second (u : Vec i j k q) := back i (front (i+j) (front (i+j+k) u))
def third (u : Vec i j k q) := back (i+j) (front (i+j+k) u)

lemma dot_grp (a b c : ℝ) (u : Vec i j k q) : dot (grp i j k q a b c) u =
    a*(∑ l, first u l) + b*(∑ l, second u l) + c*(∑ l, third u l) := by
  unfold grp cat first second third
  rw [dot_split (k := i+j+k),front_append,back_append,dot_zero_left,add_zero,
    dot_split (k := i+j),front_append,back_append,dot_split (k := i),front_append,back_append]
  simp only [dot,mul_sum]

lemma grp_dot (a b c d e f : ℝ) :
    dot (grp i j k q a b c) (grp i j k q d e f) = a*(i*d)+b*(j*e)+c*(k*f) := by
  rw [dot_grp]
  simp only [first,second,third,grp,cat,front_append,back_append,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

lemma grp_sub (a b c d e f r : ℝ) :
    grp i j k q a b c - r • grp i j k q d e f =
      grp i j k q (a-r*d) (b-r*e) (c-r*f) := by
  apply sub_eq_zero.mp
  apply (dot_self_eq_zero _).mp
  suffices h : ∀ u, dot (grp i j k q a b c - r • grp i j k q d e f -
      grp i j k q (a-r*d) (b-r*e) (c-r*f)) u = 0 from h _
  intro u
  rw [dot_sub_left,dot_sub_left,dot_smul_left,dot_grp,dot_grp,dot_grp]
  ring

def Noise.vec (N : Noise i j k q) := cat N.u N.v N.w N.b

lemma Noise.norm (N : Noise i j k q) : dot N.vec N.vec = N.size := by
  unfold vec cat size
  rw [dot_split (k := i+j+k),front_append,back_append,dot_split (k := i+j),front_append,
    back_append,dot_split (k := i),front_append,back_append]

lemma sum_of_mu {v : Fin i → ℝ} (hv : μ v = 0) : ∑ l, v l = 0 := by
  by_cases h : i = 0
  · subst i; simp
  rw [sum_mu (Nat.pos_of_ne_zero h),hv,mul_zero]

lemma Noise.perp (N : Noise i j k q) (a b c : ℝ) : dot (grp i j k q a b c) N.vec = 0 := by
  rw [dot_grp]
  simp only [first,second,third,vec,cat,front_append,back_append,sum_of_mu N.hu,
    sum_of_mu N.hv,sum_of_mu N.hw,mul_zero,add_zero]

lemma exists_noise (v : Vec i j k q) (hv : ∀ a b c, dot (grp i j k q a b c) v = 0) :
    ∃ N : Noise i j k q, N.vec = v := by
  simp only [dot_grp] at hv
  refine ⟨⟨first v,second v,third v,back (i+j+k) v,?_,?_,?_⟩,?_⟩
  · unfold μ; rw [show ∑ l, first v l = 0 by simpa using hv 1 0 0,zero_div]
  · unfold μ; rw [show ∑ l, second v l = 0 by simpa using hv 0 1 0,zero_div]
  · unfold μ; rw [show ∑ l, third v l = 0 by simpa using hv 0 0 1,zero_div]
  · have h {m n : ℕ} (a : Fin (m+n) → ℝ) : Fin.append (front m a) (back m a) = a := by
      funext l
      refine Fin.addCases ?_ ?_ l
      · intro r; rw [Fin.append_left]; rfl
      · intro r; rw [Fin.append_right]; rfl
    simp only [Noise.vec,cat,first,second,third,h]

lemma projection (v : Vec i j k q) :
    ∃ a b c : ℝ, ∀ d e f, dot (grp i j k q d e f) (v-grp i j k q a b c) = 0 := by
  have h {m : ℕ} (w : Fin m → ℝ) : ∑ l, w l = m*μ w := by
    by_cases hm : m = 0
    · subst m; simp
    exact sum_mu (Nat.pos_of_ne_zero hm) _
  refine ⟨μ (first v),μ (second v),μ (third v),fun d e f => ?_⟩
  rw [dot_sub_right,grp_dot,dot_grp,h (first v),h (second v),h (third v),sub_self]

end
end Halfspace.Two.Event
