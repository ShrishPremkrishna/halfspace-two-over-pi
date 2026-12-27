import Half.SelSmall

/-! # Removing the sign restriction in the near-cell reduction -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {rows : List ContactRow} {a : Fin n → ℝ}

lemma moment_abs (a : Fin n → ℝ) : F (fun i => |a i|) = F a := by
  let f : Cube n → Cube n := fun x i => if a i < 0 then !(x i) else x i
  have inv : Function.Involutive f := fun x => by
    funext i
    by_cases hi : a i < 0 <;> simp [f, hi]
  let e : Cube n ≃ Cube n := ⟨f, f, inv, inv⟩
  rw [F, F, ← Ex_equiv e (fun x => |lin a x|)]
  refine Ex_congr fun x => congrArg abs ?_
  refine sum_congr rfl fun i _ => ?_
  change |a i| * sg (x i) = a i * sg (f x i)
  by_cases hi : a i < 0
  · simp [f, hi, abs_of_neg hi, sg_not]
  · simp [f, hi, abs_of_nonneg (le_of_not_gt hi)]

lemma listed_signs {k l : Fin n → ℤ} {r : ℝ} (h : Listed rows k r)
    (hs : ∀ i, |l i| = |k i|) (hm : mass l = mass k) : Listed rows l r := by
  have ha (i : Fin n) : (l i).natAbs = (k i).natAbs := by
    exact_mod_cast (show ((l i).natAbs:ℤ) = (k i).natAbs by simpa using hs i)
  have hv (i : Fin n) : vec l i ^ 4 = vec k i ^ 4 := by
    unfold vec
    exact_mod_cast (show l i ^ 4 = k i ^ 4 by
      rw [← Even.pow_abs (by decide : Even 4) (l i), hs, Even.pow_abs (by decide : Even 4)])
  simpa only [Listed, flat, hs, hm, ratio, hv, Matches, multiplicity, ha] using h

lemma contact_signs (h : Contact rows (fun i => |a i|)) : Contact rows a := by
  obtain ⟨k,r,hk⟩ := h
  let l := fun i => if a i < 0 then -k i else k i
  have hs (i : Fin n) : |l i| = |k i| := by unfold l; split <;> simp
  have hm : mass l = mass k := by
    rw [mass, mass, dot_self_eq, dot_self_eq]
    refine sum_congr rfl fun i _ => ?_
    unfold vec l
    split <;> simp
  have hd : dot a (vec l) = dot (fun i => |a i|) (vec k) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : a i < 0
    · simp [vec, l, hi, abs_of_neg hi]
    · simp [vec, l, hi, abs_of_nonneg (le_of_not_gt hi)]
  have he : (∑ i, l i) = (∑ i, k i) - 2 * ∑ i, if a i < 0 then k i else 0 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold l
    split <;> ring
  refine ⟨l,r,?_,?_,hk.nonneg,listed_signs hk.listed hs hm,?_,?_⟩
  · rw [hm]; exact hk.pos
  · have := hk.parity; omega
  · rw [hd]; exact hk.forward
  · rw [hm,hd]; exact hk.cap

lemma selects_signs (h : Selects rows (fun i => |a i|)) : Selects rows a := by
  intro hf
  exact contact_signs (h (by rwa [moment_abs]))

theorem small_of_near (hn : SmallNear rows) : Small rows 0.20 := by
  intro m v hv hu
  apply selects_signs
  apply small_nonneg hn _ (fun _ => abs_nonneg _) hu
  simpa only [dot_self_eq, sq_abs] using hv

end
end Halfspace.Two.Sel
