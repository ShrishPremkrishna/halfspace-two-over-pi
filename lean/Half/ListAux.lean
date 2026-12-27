import Half.ListMoment

/-! # An auxiliary sum of signs on one group

Charge the residual after subtracting the conditional correlation of a
group sum. The representative of the drift may be shifted by any
multiple of the block normal. -/
namespace Halfspace.Two.Test
open Real Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {v : Fin n → ℝ} {b : ℕ}

noncomputable def groupSigns (w : Fin n → ℕ) (b : ℕ) (x : Cube n) :=
  ∑ i, if w i = b then sg (x i) else 0

lemma signs_le (hw : Matches w g) (hb : b ≠ 0) (x : Cube n) :
    |groupSigns w b x| ≤ freq g b := by
  unfold groupSigns
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [freq,← hw.sum_all _ (by simp [Ne.symm hb]), Nat.cast_sum]
  apply sum_le_sum
  intro i _
  split <;> simp [abs_sg]

def auxNum (g : Groups) (b i : ℕ) : ℤ :=
  (if i = b then (count g : ℤ) else 0) +
    ((freq g b : ℤ) - if i = b then 1 else 0) * numerator g [i,b]

private lemma sign_component (hw : Matches w g) (he : total g = 2 * center g)
    (hb : b ≠ 0) (hp : 0 < prob (block w)) (hz : 0 < count g) (i : Fin n) :
    auxVec (block w) (groupSigns w b) i * count g = (auxNum g b (w i):ℝ) := by
  let A := fun j => if w j = b then
    (if i = j then (count g:ℤ) else numerator g [w i,b]) else 0
  have heq : auxVec (block w) (groupSigns w b) i * count g = ∑ j, (A j : ℝ) := by
    simp only [auxVec,groupSigns,sum_mul,cond_sum]
    apply sum_congr rfl
    intro j _
    unfold A
    by_cases hj : w j = b
    · have hcov : cond (block w) (fun x => (if w j = b then sg (x j) else 0) * sg (x i)) =
          cov (block w) i j := by rw [cov_swap]; simp [cov,hj]
      rw [hcov,ite_eq_left hj]
      split
      · subst j; rw [cov_self hp,one_mul]; norm_cast
      · rename_i hij
        have hc : cov (block w) i j = (numerator g [w i,w j] : ℝ) / count g := by
          simpa [show charList [i,j] = fun x => sg (x i) * sg (x j) by
            funext x; simp [charList], cov] using hw.moment_eq he (l := [i,j]) (by simp [hij])
        rw [hc,hj,div_mul_cancel₀ _ (by positivity)]
    simp [hj,cond,ties]
  have hsum : (∑ j, A j) = auxNum g b (w i) := by
    let F := fun j : ℕ => (if j = b then (1:ℤ) else 0)*numerator g [w i,b]
    have h := axis hw [i] (by simp) A F (by simp [F,Ne.symm hb])
      (fun j hj => by simp [A,F,Ne.symm (show j ≠ i by simpa using hj),ite_mul])
    have hF : groupSum g F = (freq g b:ℤ)*numerator g [w i,b] := by
      rw [← hw.sum_all _ (by simp [F,Ne.symm hb]),freq,← hw.sum_all _ (by simp [Ne.symm hb])]
      simp [F,← sum_filter]
    rw [h,rest,hF,auxNum]
    simp [A,F,sub_mul]
  rw [heq,← Int.cast_sum,hsum]

def auxError (g : Groups) (b : ℕ) (T l A : ℤ) : ℤ :=
  groupSum g fun i => (T*corr g i - l*auxNum g b i - A*i)^2

lemma aux_drift (hw : Matches w g) (he : total g = 2 * center g)
    (hb : b ≠ 0) (hp : 0 < prob (block w)) (hz : 0 < count g)
    {T l A V : ℤ} (hv : 0 ≤ V) (herr : auxError g b T l A ≤ V^2)
    (ho : dot (vec (block w)) v = 0) (hu : dot v v = 1) :
    -(V:ℝ) ≤ (T:ℝ) * 2^size g * drift (block w) v -
      l * count g * aux (block w) (groupSigns w b) v := by
  let f := fun i : ℕ => T*corr g i - l*auxNum g b i - A*i
  let r := fun i => (f (w i):ℝ)
  have heq : r = ((T:ℝ)*2^size g) • strictVec (block w) -
      ((l:ℝ)*count g) • auxVec (block w) (groupSigns w b) - (A:ℝ) • vec (block w) := by
    funext i
    simp only [r,f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hw.strict_eq he,vec,block]
    push_cast
    rw [← sign_component hw he hb hp hz]
    field_simp
  have hsq : dot r r = (auxError g b T l A:ℝ) := by
    rw [dot_self_eq,auxError,← hw.sum_all _ (by simp [auxNum,Ne.symm hb,numerator])]
    simp [r,f]
  have ha : dot v (auxVec (block w) (groupSigns w b)) =
      aux (block w) (groupSigns w b) v := by
    simp only [aux,auxVec,lin,mul_sum,dot,cond_sum]
    apply sum_congr rfl
    intro i _
    rw [← cond_mul]
    congr 1
    funext x
    ring
  have h := dot_cs r v
  rw [hu,mul_one,hsq,heq,dot_sub_left,dot_sub_left,dot_smul_left,dot_smul_left,
    dot_smul_left,ho,mul_zero,sub_zero,dot_comm (auxVec _ _) v,ha,dot_comm (strictVec _)] at h
  unfold strictVec at h
  rw [← Ex_mul_lin] at h
  apply neg_le.mp
  apply le_of_sq_le_sq _ (by positivity)
  rw [neg_sq]
  exact h.trans (by exact_mod_cast herr)

end Halfspace.Two.Test
