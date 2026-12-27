import Half.TestPatterns

/-! # The packed integers represent the shifted direct quartic -/
namespace Halfspace.Two.Test
noncomputable section
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {p : Plan}

def denom (g : Groups) (p : Plan) : ℝ :=
  8 * (p.height : ℝ)^3 * p.scale * count g

lemma Valid.denom_pos (hv : Valid w g p) : 0 < denom g p := by
  have h := hv.height
  unfold Plan.h at h
  have ht := hv.scale_pos
  have hz := hv.count_pos
  have hh := (div_pos_iff_of_pos_right (by positivity : 0 < (p.scale : ℝ))).mp h
  unfold denom
  positivity

def cubic (w : Fin n → ℕ) (g : Groups) (p : Plan) (f : Cubic) : Three n := fun i j k =>
  4 / denom g p * (
    if i = j then if j = k then (f.S (w i) : ℝ) else 2/3 * f.V (w i) (w k)
    else if i = k then 2/3 * f.V (w i) (w j)
    else if j = k then 2/3 * f.V (w j) (w i)
    else 4 * f.U (w i) (w j) (w k))

lemma cubic_swap (w : Fin n → ℕ) (g : Groups) (p : Plan) (f : Cubic) (i j k : Fin n) :
    cubic w g p f i j k = cubic w g p f j i k := by
  unfold cubic
  have := f.swap (w i) (w j) (w k)
  grind

lemma cubic_swap' (w : Fin n → ℕ) (g : Groups) (p : Plan) (f : Cubic) (i j k : Fin n) :
    cubic w g p f i j k = cubic w g p f i k j := by
  unfold cubic
  have := f.swap' (w i) (w j) (w k)
  grind

lemma cov_num (hw : Matches w g) (hv : Valid w g p) {i j : Fin n} (h : i ≠ j) :
    cov (block w) i j = (numerator g [w i,w j] : ℝ) / count g := by
  simpa [show charList [i,j] = fun x => sg (x i) * sg (x j) by funext x; simp [charList], cov] using hw.moment_eq hv.even (l := [i,j]) (by simp [h])

lemma joint_num (hw : Matches w g) (hv : Valid w g p) {i j k l : Fin n}
    (h : [i,j,k,l].Nodup) :
    joint (block w) i j k l = (numerator g [w i,w j,w k,w l] : ℝ) / count g := by
  simpa [show charList [i,j,k,l] = fun x => sg (x i)*sg (x j)*(sg (x k)*sg (x l)) by
    funext x; simp [charList, mul_assoc], joint] using hw.moment_eq hv.even h

lemma coeff_eq (hv : Valid w g p) :
    coeff 0 p.h = 4 * (p.T : ℝ) * count g / denom g p := by
  have ht := hv.scale_pos
  have hz := hv.count_pos
  simp only [coeff, Plan.h, Plan.T, denom, Int.cast_pow, sub_zero]
  rw [div_pow, mul_div_assoc', one_div_div]
  field_simp
  ring

lemma entry_eq (hv : Valid w g p) (i j : Fin n) :
    entry (block w) p.y p.u p.h (coeff 0 p.h) i j =
    (4 * (p.A : ℝ) * count g / denom g p) * cov (block w) i j -
      (4 * (p.H : ℝ) * count g / denom g p) * idMat n i j := by
  have ht := hv.scale_pos
  have hz := hv.count_pos
  have hh : 0 < (p.height : ℝ) := (div_pos_iff_of_pos_right (by positivity : 0 < (p.scale : ℝ))).mp hv.height
  rw [entry, coeff_eq hv]
  unfold Plan.h Plan.y Plan.u Plan.A Plan.H Plan.T denom
  push_cast
  field_simp
  ring

private lemma num_swap (hw : Matches w g) (hv : Valid w g p) {i j k l : Fin n}
    (h : [i,j,k,l].Nodup) :
    numerator g [w i,w k,w j,w l] = numerator g [w i,w j,w k,w l] ∧
    numerator g [w i,w l,w j,w k] = numerator g [w i,w j,w k,w l] := by
  exact ⟨(numerator_perm hw hv h (List.Perm.cons i (List.Perm.swap ..))).symm,
    (numerator_perm hw hv h (List.Perm.cons i
      ((List.Perm.cons j (List.Perm.swap ..)).trans (List.Perm.swap ..)))).symm⟩

set_option maxHeartbeats 1500000 in
theorem identity (hw : Matches w g) (hv : Valid w g p) (f : Cubic) :
    sym (gramReal (matrix w g p f) (denom g p)) =
      sym (directTensor (block w) (p.y+p.u/2) p.u p.h (coeff 0 p.h) 0 +
        shift (vec (block w)) (cubic w g p f)) := by
  have hz : (count g : ℝ) ≠ 0 := by exact_mod_cast hv.count_pos.ne'
  apply sym_cases
  all_goals
    intros
    rw [sym_matrix hw hv, sym_rhs _ _ _ _ _ _ (cubic_swap w g p f) (cubic_swap' w g p f)]
    simp only [entry_eq hv]
    simp only [coeff_eq hv, joint_pair, cov_self hv.prob_pos]
  · simp [matrix, cubic, diag, vec, block, idMat]
    ring
  · rename_i i j hij
    simp [matrix, cubic, triple, vec, block, idMat, hij, cov_num hw hv hij]
    field_simp
    ring
  · rename_i i j hij
    simp [matrix, cubic, twice, vec, block, idMat, hij]
    ring
  · rename_i i j k hij hik hjk
    simp [matrix, cubic, vec, block, idMat, hij, hik, hjk,
      Ne.symm hjk, once_swap hw hv f i k j hjk.symm, cov_num hw hv hjk]
    unfold once
    push_cast
    field_simp
    ring
  · rename_i i j k l hij hik hil hjk hjl hkl
    have h : [i,j,k,l].Nodup := by simp [*]
    obtain ⟨h₁,h₂⟩ := num_swap hw hv h
    simp [matrix, cubic, vec, block, idMat, hij, hik, hil, hjk, hjl, hkl,
      Ne.symm hjk, Ne.symm hjl, Ne.symm hkl,
      distinct, h₁, h₂, joint_num hw hv h, f.swap, f.swap']
    field_simp
    ring

end
end Halfspace.Two.Test
