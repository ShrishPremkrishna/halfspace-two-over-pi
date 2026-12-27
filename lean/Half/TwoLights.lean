import Half.NullSwitch

/-! # Conditioning on the last two signs -/
namespace Halfspace.Two.Lights
open Real Finset G Y
noncomputable section
variable {h q : ℕ}

lemma pair_law (u : Fin 2 → ℝ) (f : ℝ → ℝ → ℝ) :
    (Ex fun y => f (total y) (lin u y)) =
    ((f 2 (u 0+u 1) + f (-2) (-(u 0+u 1)))/2 +
     (f 0 (u 0-u 1) + f 0 (-(u 0-u 1)))/2)/2 := by
  rw [Ex_succ,Ex_succ,ex_empty]
  simp only [total,lin,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  norm_num [sg]
  ring_nf

lemma even_gap (he : Even h) (x : Cube h) :
    total x = 0 ∨ 2 ≤ |total x| := by
  obtain ⟨m,rfl⟩ := he
  rw [total,lin_one]
  push_cast
  set c := #{i | x i = true}
  rcases lt_trichotomy c m with h|h|h
  · have : (c:ℝ)+1 ≤ m := by exact_mod_cast h
    right; exact le_trans (by linarith) (neg_le_abs _)
  · left; rw [h]; ring
  · have : (m:ℝ)+1 ≤ c := by exact_mod_cast h
    right; exact le_trans (by linarith) (le_abs_self _)

lemma odd_gap (he : Odd h) (x : Cube h) : 1 ≤ |total x| := by
  obtain ⟨m,rfl⟩ := he
  rw [total,lin_one]
  push_cast
  set c := #{i | x i = true}
  rcases le_or_gt c m with h|h
  · have : (c:ℝ) ≤ m := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  · have : (m:ℝ)+1 ≤ c := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)

lemma even_mean (hh : 0 < h) (he : Even h) :
    twoMean h 2 = (2*h+1)*pn h := by
  have hf : (Ex fun x : Cube h => |total x|) = h * pn h := by
    have hl := flat_moment (q := 0) hh he
    rw [Ex_join (finSumFinEquiv : Fin h ⊕ Fin 0 ≃ _)] at hl
    simpa only [lin_flat,Ex_const,total] using hl
  have ht : (Ex fun x : Cube h => if total x = 0 then 1 else 0) = pn h := by
    simp only [total,block_zero he,Ex_card,pn]
  have hx (x : Cube h) :
      (Ex fun y : Cube 2 => |value x y|) = 2*|total x|+(if total x=0 then 1 else 0) := by
    unfold value
    rw [pair_law (fun _ => 0) (fun z _ => |2*total x+z|)]
    rcases even_gap he x with h|h
    · rw [h]; norm_num
    rcases le_abs.mp h with h|h
    · rw [ite_eq_right (by linarith : total x ≠ 0)]
      repeat' rw [abs_of_nonneg (by linarith)]
      ring
    · rw [ite_eq_right (by linarith : total x ≠ 0)]
      repeat' rw [abs_of_nonpos (by linarith)]
      ring
  rw [twoMean,block_formula]
  simp only [hx,Ex_add,Ex_mul_left,hf,ht]
  ring

lemma odd_mean (he : Odd h) :
    twoMean h 2 = 2*(h+1 : ℝ)*pn (h+1) ∧
    offMean h 2 = (2*h+1 : ℝ)*pn (h+1)/2 := by
  have he' : Even (h+1) := by obtain ⟨m,rfl⟩ := he; exact ⟨m+1,by omega⟩
  have hn : 0 < h+1 := Nat.succ_pos _
  have hf : (Ex fun x : Cube (h+1) => |total x|) = (h+1:ℝ)*pn (h+1) := by
    have hl := flat_moment (q := 0) hn he'
    rw [Ex_join (finSumFinEquiv : Fin (h+1) ⊕ Fin 0 ≃ _)] at hl
    simpa only [lin_flat,Ex_const,total,Nat.cast_add,Nat.cast_one] using hl
  have ht := block_coef he' hn 0
  rw [Ex_succ] at hf ht
  simp only [total,lin_cons,sg,Fin.cons_zero,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_neg_one,Fin.tail_def] at hf ht
  have hx (x : Cube h) :
      (Ex fun y : Cube 2 => |value x y|) =
        2*((|1+total x|+|(-1)+total x|)/2) := by
    unfold value
    rw [pair_law (fun _ => 0) (fun z _ => |2*total x+z|)]
    rcases le_abs.mp (odd_gap he x) with h|h
    · repeat' rw [abs_of_nonneg (by linarith)]
      ring
    · repeat' rw [abs_of_nonpos (by linarith)]
      ring
  have hy (x : Cube h) :
      (Ex fun y : Cube 2 => Real.sign (value x y)*total y) =
        (Real.sign (1+total x)+ -(Real.sign (-1+total x)))/2 := by
    unfold value
    rw [pair_law (fun _ => 0) (fun z _ => Real.sign (2*total x+z)*z)]
    rw [show 2*total x+2 = 2*(1+total x) by ring,
      show 2*total x+ -2 = 2*(-1+total x) by ring,sign_smul (by norm_num : (0:ℝ)<2),
      sign_smul (by norm_num : (0:ℝ)<2)]
    ring
  have hm : twoMean h 2 = 2*(h+1 : ℝ)*pn (h+1) := by
    rw [twoMean,block_formula,Ex_congr hx,Ex_mul_left]
    unfold total
    rw [hf]; ring
  refine ⟨hm,?_⟩
  have hu : twoMean h 2 = 2 * offMean h 2 + pn (h+1) := by
    rw [twoMean,offMean,block_formula,block_formula,← ht,← Ex_mul_left,← Ex_add]
    apply Ex_congr
    intro x
    rw [← total,← hy, ← Ex_mul_left,← Ex_add]
    apply Ex_congr
    intro y
    rw [← sign_mul_abs']
    unfold value; ring
  linarith only [hm,hu]

lemma even_tie (he : Even h) (v : Fin h → ℝ) (u : Fin 2 → ℝ) (b : Fin q → ℝ) :
    tieAbs v u b = pn h/2 *
      E (fun x y => |form v (Fin.cons (u 0-u 1) b : Fin (q+1) → ℝ) x y|) := by
  let B := (Fin.cons (u 0-u 1) b : Fin (q+1) → ℝ)
  have hx (x : Cube h) : (Ex fun y => if value x y = 0 then
      shifted b (lin v x+lin u y) else 0) =
      (if total x = 0 then shifted B (lin v x) else 0)/2 := by
    unfold value
    rw [pair_law u (fun z a => if 2*total x+z = 0 then shifted b (lin v x+a) else 0)]
    have h : 2*total x+2 ≠ 0 ∧ 2*total x+ -2 ≠ 0 := by
      rcases even_gap he x with h|h
      · rw [h]; norm_num
      rcases le_abs.mp h with h|h <;> constructor <;> linarith
    rw [ite_eq_right h.1,ite_eq_right h.2]
    by_cases ht : total x = 0
    · rw [ite_eq_left ht,ite_eq_left (by rw [ht]; ring : 2*total x+0=0),
        ite_eq_left (by rw [ht]; ring : 2*total x+0=0)]
      unfold B shifted
      rw [Ex_succ]
      simp only [lin_cons,Fin.cons_zero,Fin.tail_cons,sg,ite_true,Bool.false_eq_true,ite_false,
        mul_one,mul_neg_one,← add_assoc,Ex_div,Ex_add]
      ring
    · simp [ht]
  rw [tieAbs,Ex_congr hx,Ex_div]
  refine (congrArg (fun z : ℝ => z/2) (on_slice he (fun x => shifted B (lin v x)))).trans ?_
  unfold B shifted E form
  ring

lemma odd_tie (he : Odd h) (v : Fin h → ℝ) (u : Fin 2 → ℝ) (b : Fin q → ℝ) :
    tieAbs v u b = pn (h+1)/2 *
      E (fun x y => |form (Fin.cons (u 0+u 1) v : Fin (h+1) → ℝ) b x y|) := by
  let a := (Fin.cons (u 0+u 1) v : Fin (h+1) → ℝ)
  have he' : Even (h+1) := by obtain ⟨m,rfl⟩ := he; exact ⟨m+1,by omega⟩
  have hx : tieAbs v u b = (Ex fun x : Cube (h+1) =>
      if total x = 0 then shifted b (lin a x) else 0)/2 := by
    rw [tieAbs,Ex_succ,← Ex_div]
    apply Ex_congr
    intro x
    unfold value
    rw [pair_law u (fun z w => if 2*total x+z = 0 then shifted b (lin v x+w) else 0)]
    have h : 2*total x+0 ≠ 0 := by
      rcases le_abs.mp (odd_gap he x) with h|h <;> linarith
    rw [ite_eq_right h,ite_eq_right h,add_zero,zero_div,add_zero]
    simp only [a,total,lin_cons,Fin.cons_zero,sg,ite_true,Bool.false_eq_true,
      ite_false,mul_one,mul_neg_one,Fin.tail_cons]
    simp only [Fin.tail_def]
    rw [add_comm (u 0+u 1),add_comm (-(u 0+u 1))]
    have h₁ (w : ℝ) : 2*w+2 = 0 ↔ 1+w=0 := by constructor <;> intro <;> linarith
    have h₂ (w : ℝ) : 2*w+ -2 = 0 ↔ -1+w=0 := by constructor <;> intro <;> linarith
    simp only [h₁,h₂]
    rfl
  rw [hx]
  refine (congrArg (fun z : ℝ => z/2) (on_slice he' (fun x => shifted b (lin a x)))).trans ?_
  unfold a shifted E form
  ring

end
end Halfspace.Two.Lights
