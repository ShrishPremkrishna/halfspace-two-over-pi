import Half.ListTilt

/-! # Exact cross moments for a signed pair

On the tie slice the covariance column for a pair can be read from
the same two-point counts as the direct certificate. Work modulo
both the normal and the pair when estimating the orthogonal remainder.
-/
namespace Halfspace.Two.Test
open Real Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {b u : Fin n → ℝ}
  {T A B V : ℤ}

def pairMass (g : Groups) (x y : ℕ) (s : ℤ) :=
  (count g : ℤ) + s * numerator g [x,y]

def crossRow (g : Groups) (x y : ℕ) (s : ℤ) (z : ℕ) :=
  numerator g [x,z] + s * numerator g [y,z]

def crossCost (g : Groups) (x y : ℕ) (s T A B : ℤ) :=
  let r := T * pairMass g x y s - B
  (r - A*x)^2 + (s*r - A*y)^2 +
    rest g [x,y] (fun z => (T * crossRow g x y s z - A*z)^2)

namespace PairData
variable (a : PairData b)

def sgnPair := a.s * a.t

def column (w : Fin n → ℕ) (g : Groups) (i : Fin n) :=
  let M := pairMass g (w a.i) (w a.j) a.sgnPair
  if i = a.i then M else if i = a.j then a.sgnPair * M
  else crossRow g (w a.i) (w a.j) a.sgnPair (w i)

def remCol (w : Fin n → ℕ) (g : Groups) (T A B : ℤ) (i : Fin n) :=
  T * a.column w g i - A * w i -
    B * ((if i = a.i then 1 else 0) + (if i = a.j then a.sgnPair else 0))

lemma remCol_sq (hw : Matches w g) (T A B : ℤ) :
    ∑ i, (a.remCol w g T A B i)^2 = crossCost g (w a.i) (w a.j) a.sgnPair T A B := by
  have h := axis hw [a.i,a.j] (by simp [a.ne]) (fun i => (a.remCol w g T A B i)^2)
    (fun z => (T * crossRow g (w a.i) (w a.j) a.sgnPair z - A*z)^2)
    (by simp [crossRow,numerator]) (by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
      simp [remCol,column,hi.1,hi.2])
  rw [h]
  simp [crossCost,remCol,column,a.ne,a.ne.symm]
  ring

private lemma pair_num (hw : Matches w g) (he : total g = 2 * center g)
    (hz : 0 < count g) {i j : Fin n} (hij : i ≠ j) :
    (count g : ℝ) * cov (block w) i j = (numerator g [w i,w j] : ℝ) := by
  have hc : cov (block w) i j = (numerator g [w i,w j] : ℝ)/(count g:ℝ) := by
    simpa [show charList [i,j] = fun x => sg (x i) * sg (x j) by
      funext x; simp [charList], cov] using hw.moment_eq he (l := [i,j]) (by simp [hij])
  rw [hc,mul_div_cancel₀ _ (by positivity)]

lemma column_eq (hw : Matches w g) (he : total g = 2 * center g)
    (hz : 0 < count g) (hp : 0 < prob (block w)) (i : Fin n) :
    (a.column w g i:ℝ) = (count g:ℝ)*cov (block w) a.i i +
      a.sgnPair * ((count g:ℝ)*cov (block w) a.j i) := by
  by_cases hi : i = a.i
  · subst i
    rw [cov_self hp, cov_swap _ a.j, pair_num hw he hz a.ne]
    simp [column,pairMass]
  by_cases hj : i = a.j
  · subst i
    rw [cov_self hp,pair_num hw he hz a.ne]
    have h : (a.sgnPair:ℝ)^2 = 1 := by
      rcases a.left with ha|ha <;> rcases a.right with hb|hb <;> norm_num [sgnPair,ha,hb]
    simp [column,pairMass,hi]
    linarith only [congrArg (fun t => t*(numerator g [w a.i,w a.j]:ℝ)) h]
  rw [pair_num hw he hz (Ne.symm hi),pair_num hw he hz (Ne.symm hj)]
  simp [column,hi,hj,crossRow]

lemma tied_coord (hw : Matches w g) (he : total g = 2 * center g)
    (hz : 0 < count g) (hp : 0 < prob (block w)) (i : Fin n) :
    2^size g * ties (block w) (fun x => lin b x * sg (x i)) =
      (a.s:ℝ)*a.column w g i := by
  have h : cond (block w) (fun x => lin b x * sg (x i)) =
      a.s * cov (block w) a.i i + a.t * cov (block w) a.j i := by
    have hlin (x : Cube n) : lin b x = a.s * sg (x a.i) + a.t * sg (x a.j) := by
      conv_lhs => rw [a.eq]
      simp [lin,add_mul,sum_add_distrib]
    simp only [hlin,add_mul,mul_assoc,cov,cond,ties]
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,← Ex_mul_left,← Ex_mul_left,← Ex_add]
    congr 1
    apply Ex_congr
    intro x; split <;> simp
  have h' := (div_eq_iff hp.ne').mp h
  rw [hw.prob_eq he] at h'
  rw [h',a.column_eq hw he hz hp]
  have hh : (a.s:ℝ)*a.sgnPair = a.t := by
    rcases a.left with ha|ha <;> simp [sgnPair,ha]
  field_simp
  linarith only [congrArg (fun t => t*cov (block w) a.j i) hh]

lemma tied_cross (hw : Matches w g) (he : total g = 2 * center g)
    (hz : 0 < count g) (hp : 0 < prob (block w)) (u : Fin n → ℝ) :
    2^size g * ties (block w) (fun x => lin b x * lin u x) =
      (a.s:ℝ)*dot (fun i => (a.column w g i:ℝ)) u := by
  have hh (x : Cube n) : lin b x * lin u x = ∑ i, u i * (lin b x * sg (x i)) := by
    conv_lhs => rhs; rw [lin]
    simp only [mul_sum,mul_left_comm]
  simp only [hh,ties,ite_sum_zero,Ex_sum,dot,mul_sum]
  apply sum_congr rfl
  intro i _
  have hr := a.tied_coord hw he hz hp i
  unfold ties at hr
  simp only [← mul_ite_zero,Ex_mul_left] at hr ⊢
  linarith only [congrArg (fun x => u i*x) hr]

lemma remCol_eq (ho : dot (vec (block w)) u = 0) (hb : dot b u = 0)
    (T A B : ℤ) :
    dot (fun i => (a.remCol w g T A B i:ℝ)) u =
      (T:ℝ) * dot (fun i => (a.column w g i:ℝ)) u := by
  have hf : (fun i => (a.remCol w g T A B i:ℝ)) =
      (T:ℝ) • (fun i => (a.column w g i:ℝ)) - (A:ℝ) • vec (block w) -
      ((B:ℝ)*a.s) • b := by
    funext i
    simp only [remCol,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vec,block,congrFun a.eq i]
    rcases a.left with h|h <;> simp [h,sgnPair]; split_ifs <;> ring
  rw [hf,dot_sub_left,dot_sub_left,dot_smul_left,dot_smul_left,dot_smul_left,
    ho,hb,mul_zero,mul_zero,sub_zero,sub_zero]

lemma cross_sq (hw : Matches w g) (he : total g = 2 * center g)
    (hz : 0 < count g) (hp : 0 < prob (block w))
    (ho : dot (vec (block w)) u = 0) (hb : dot b u = 0) (hu : dot u u = 1)
    (T A B : ℤ) :
    ((T:ℝ)*2^size g*ties (block w) (fun x => lin b x * lin u x))^2 ≤
      (crossCost g (w a.i) (w a.j) a.sgnPair T A B:ℝ) := by
  have hc := dot_cs (fun i => (a.remCol w g T A B i:ℝ)) u
  rw [a.remCol_eq ho hb,hu,mul_one,dot_self_eq] at hc
  rw [mul_assoc,a.tied_cross hw he hz hp, mul_left_comm,mul_pow,
    show (a.s:ℝ)^2=1 by rcases a.left with h|h <;> norm_num [h],one_mul,← a.remCol_sq hw]
  push_cast
  exact hc

lemma pair_cross (hw : Matches w g) (he : total g = 2 * center g)
    (hz : 0 < count g) (hp : 0 < prob (block w)) :
    2^size g*ties (block w) (fun x => lin b x * lin b x) =
      2*(pairMass g (w a.i) (w a.j) a.sgnPair:ℝ) := by
  rw [a.tied_cross hw he hz hp]
  have hd : dot (fun i => (a.column w g i:ℝ)) b =
      (a.column w g a.i:ℝ)*a.s+(a.column w g a.j:ℝ)*a.t := by
    conv_lhs => rhs; rw [a.eq]
    simp [dot,mul_add,sum_add_distrib]
  rw [hd]
  simp only [column,ite_true,ite_eq_right a.ne.symm,Int.cast_mul]
  generalize (pairMass g (w a.i) (w a.j) a.sgnPair:ℝ) = z
  rcases a.left with h|h <;> rcases a.right with h'|h' <;>
    norm_num [h,h',sgnPair] <;> ring

end PairData
end Halfspace.Two.Test
