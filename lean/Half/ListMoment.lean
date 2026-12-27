import Half.TestContact

/-! # Direct certificates for the conditional absolute moment alone

The identity in TestIdentity is packaged with a valid stability plan.
Use a reference plan with the same tangent and large scalar bounds.
Changing the scalar term adds just a multiple of the identity on
symmetric ordered pairs. This also works for blocks where the global
stability comparison cannot use the direct test. -/
namespace Halfspace.Two.Test
open Finset Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {p : Plan} {f : Cubic} {a : Prices}

def referencePlan (p : Plan) : Plan :=
  ⟨p.scale, p.scale, p.height, 10^12 * p.scale, 10^12 * p.scale⟩

def gain (g : Groups) (p : Plan) : ℤ :=
  2 * ((referencePlan p).H - p.H) * count g

def bump (d : ℤ) (i j k l : Fin n) : ℤ :=
  (if i = k ∧ j = l then d else 0) + (if i = l ∧ j = k then d else 0)

private lemma adjust_matrix (w : Fin n → ℕ) (g : Groups) (p : Plan) (f : Cubic)
    (i j k l : Fin n) :
    matrix w g p f i j k l =
      matrix w g (referencePlan p) f i j k l + bump (gain g p) i j k l := by
  have hd (u : ℕ) : diag g p f u = diag g (referencePlan p) f u + (gain g p + gain g p) := by
    unfold diag gain
    rw [show (referencePlan p).A = p.A from rfl,show (referencePlan p).T = p.T from rfl]
    ring
  have ht (u v : ℕ) : twice g p f u v = twice g (referencePlan p) f u v + gain g p := by
    unfold twice gain
    rw [show (referencePlan p).A = p.A from rfl,show (referencePlan p).T = p.T from rfl]
    ring
  unfold matrix bump
  dsimp only
  simp only [hd,ht,show triple g (referencePlan p) f = triple g p f from rfl,
    show once g (referencePlan p) f = once g p f from rfl,
    show distinct g (referencePlan p) f = distinct g p f from rfl]
  grind

private lemma moment_swap (hw : Matches w g) (hv : Valid w g (referencePlan p))
    (f : Cubic) (i j k l : Fin n) :
    matrix w g p f i j k l = matrix w g p f k l i j := by
  rw [adjust_matrix, adjust_matrix w g p f k l, matrix_swap hw hv]
  unfold bump
  grind

private lemma eval_bump (v : Fin n → ℝ) (d : ℤ) (z : ℝ) :
    eval₄ v (gramReal (bump d) z) = 2 * d / z * (dot v v)^2 := by
  have h (i j : Fin n) : (∑ k, ∑ l, gramReal (bump d) z i j k l *
      (v i * v j) * (v k * v l)) = 2 * d / z * (v i * v i) * (v j * v j) := by
    simp only [gramReal,bump,Int.cast_add,apply_ite Int.cast,Int.cast_zero,add_div,add_mul,
      sum_add_distrib,ite_div,zero_div,ite_mul,zero_mul,ite_and]
    simp only [← ite_sum_zero, sum_ite_eq, mem_univ, ite_true]
    ring
  simp only [eval₄,h,← mul_sum,← sum_mul,dot]
  ring

def momentCheck (g : Groups) (p : Plan) (f : Cubic) (a : Prices) : Bool :=
  guard g (referencePlan p) && (types g).all fun i =>
    decide (0 < a.single i ∧ 1 ≤ loneMargin g p f a i) &&
    (types g).all fun j =>
      if i = j ∧ i ≠ 0 ∧ freq g i < 2 then true
      else decide (0 < a.pair i j ∧ 0 ≤ pairMargin g p f a i j)

private lemma moment_rows (hw : Matches w g) (hc : momentCheck g p f a = true) :
    checkRows (a.row w) (matrix w g p f) = true := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp hc
  have hv := valid hw hs
  apply decide_eq_true
  intro i j
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc _ (hw.type_mem i))
  by_cases h : i = j
  · subst j
    obtain ⟨ha,hm⟩ := of_decide_eq_true h₁
    refine ⟨by simpa [Prices.row] using ha, moment_swap hw hv f i i, ?_⟩
    simpa only [ite_true, lone_margin p f a hw] using hm
  · have ht := List.all_eq_true.mp h₂ _ (hw.type_mem j)
    rw [ite_eq_right (fun he => (hw.freq_two h he.1 he.2.1).not_gt he.2.2)] at ht
    obtain ⟨ha,hm⟩ := of_decide_eq_true ht
    refine ⟨by simpa [Prices.row,h] using ha, moment_swap hw hv f i j, ?_⟩
    simpa only [ite_eq_right h, pair_margin p f a hw h] using hm

private lemma gain_eq (hv : Valid w g (referencePlan p)) :
    2 * (gain g p : ℝ) / denom g (referencePlan p) =
    (referencePlan p).y + (referencePlan p).u - (p.y + p.u) := by
  have ht : 0 < p.scale := hv.scale_pos
  have hh : 0 < (p.height:ℝ) :=
    (div_pos_iff_of_pos_right (by positivity : 0 < (p.scale : ℝ))).mp hv.height
  have hz := hv.count_pos
  unfold gain denom Plan.H Plan.y Plan.u referencePlan
  dsimp only
  push_cast
  field_simp
  ring

theorem checked_moment (hw : Matches w g) (hc : momentCheck g p f a = true)
    {v : Fin n → ℝ} (ho : dot (vec (block w)) v = 0) (hu : dot v v = 1) :
    p.y + p.u < absMean (block w) v := by
  have hv := valid hw (Bool.and_eq_true_iff.mp hc).1
  let z := denom g (referencePlan p)
  obtain ⟨ha,hq,hr,hd⟩ := rows_of_check hv.denom_pos (moment_rows hw hc)
  have hpos := rows_pos ha hq hr hd (show 0 < dot v v by rw [hu]; exact one_pos)
  have hmat : gramReal (matrix w g p f) z =
      gramReal (matrix w g (referencePlan p) f) z + gramReal (bump (gain g p)) z := by
    funext i j k l
    simp only [gramReal, Pi.add_apply, adjust_matrix w g p,Int.cast_add,add_div]
  change 0 < eval₄ v (gramReal (matrix w g p f) z) at hpos
  rw [hmat,eval_add,eval_bump,hu,one_pow,mul_one] at hpos
  unfold z at hpos
  rw [gain_eq hv] at hpos
  have he := congrArg (eval₄ v) (identity hw hv f)
  rw [eval_sym,eval_sym,eval_add,eval_shift _ _ ho,eval_direct,
    quartic,hu,dot_zero_left,zero_pow (by decide : 2 ≠ 0),zero_div] at he
  have hb := direct_bound (block w) v hv.height zero_le_one
  linarith only [hpos,he,hb]

end Halfspace.Two.Test
