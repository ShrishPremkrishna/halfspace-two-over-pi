import Half.LightWin

/-! # Independent balanced slices in the two groups -/
namespace Halfspace.Two.Tilt
open Real Finset G Y
noncomputable section
variable {h m q : ℕ}

def common (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) :=
  Ex fun x => if total x = 0 then
    Ex fun y => if total y = 0 then shifted b (lin v x + lin u y) else 0
    else 0

lemma common_symm (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) :
    common v u b = common u v b := by
  have he {k : ℕ} (p : Prop) [Decidable p] (g : Cube k → ℝ) :
      (if p then Ex g else 0) = Ex (fun x => if p then g x else 0) := by split <;> simp_all
  rw [common,common]
  simp only [he]
  unfold Ex
  rw [← sum_div,← sum_div,sum_comm]
  simp only [div_div,mul_comm (2^(m:ℕ) : ℝ),add_comm (lin v _)]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> rfl

lemma balanced_norm (hh : 0 < h) (he : Even h) (v : Fin h → ℝ) (b : Fin q → ℝ)
    (hv : ∑ i, v i = 0) :
    2/3*√(dot v v+dot b b) ≤ E (fun x y => |form v b x y|) := by
  rcases (show h=2 ∨ 4 ≤ h by obtain ⟨j,hj⟩ := he; omega) with h2|h4
  · subst h
    rw [Lights.two_shift]
    apply le_trans _ (shifted_lower _ _)
    rw [le_div_iff₀ (by positivity)]
    apply le_sqrt_of_sq_le
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      sq_sqrt (add_nonneg (dot_self_nonneg _) (dot_self_nonneg _))]
    rw [Fin.sum_univ_two] at hv
    rw [dot_self_eq v,Fin.sum_univ_two]
    linarith only [dot_self_nonneg b,sq_nonneg (v 0),sq_nonneg (v 1),congrArg (· ^ 2) hv]
  have h1 : 2/3 ≤ m0 h := by
    apply le_sqrt_of_sq_le
    have h2 : (4:ℝ) ≤ h := by exact_mod_cast h4
    have h3 : 1/((h:ℝ)-1)^2 ≤ 1/9 := by
      rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < (h:ℝ)-1))]
      nlinarith
    linarith
  exact (mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)).trans (form_lower h4 he hv b)

def inner (u : Fin m → ℝ) (b : Fin q → ℝ) (z : ℝ) :=
  Ex fun y => if total y = 0 then shifted b (z+lin u y) else 0

lemma inner_eq (he : Even m) (u : Fin m → ℝ) (b : Fin q → ℝ) (z : ℝ) :
    inner u b z = pn m*E (fun x y => |form u (Fin.cons z b : Fin (q+1) → ℝ) x y|) := by
  have hneg : inner u b (-z) = inner u b z := by
    unfold inner
    rw [← Ex_equiv neg]
    simp only [total, lin_neg,neg_eq_zero,← neg_add,shifted_neg]
    rfl
  have h : inner u b z = Ex (fun y => if total y = 0 then
      shifted (Fin.cons z b : Fin (q+1) → ℝ) (lin u y) else 0) := by
    rw [show inner u b z = (inner u b z + inner u b (-z))/2 by rw [hneg]; ring]
    unfold inner
    rw [← Ex_add,← Ex_div]
    apply Ex_congr
    intro y
    split_ifs
    · unfold shifted
      rw [Ex_succ,← Ex_add,← Ex_div]
      simp only [lin_cons,Fin.cons_zero,Fin.tail_cons,sg,ite_true,Bool.false_eq_true,ite_false,
        mul_one,mul_neg_one,add_comm z (lin u y),add_comm (-z) (lin u y),← add_assoc]
    · ring
  rw [h]
  exact on_slice he (fun y => shifted (Fin.cons z b : Fin (q+1) → ℝ) (lin u y))

lemma common_bound (hm : 0 < m) (hm' : Even m) (hh' : Even h)
    (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) (hu : ∑ i, u i = 0)
    (hn : dot v v+dot u u+dot b b = 1) {c : ℝ}
    (hc : c*√(dot v v) ≤ E (fun x y => |form v (0 : Fin 0 → ℝ) x y|)) :
    pn h*pn m*(2/3)*(1-dot v v+c*dot v v) ≤ common v u b := by
  let B := dot v v
  have hb : 0 ≤ B := dot_self_nonneg _
  have hk (z : ℝ) : pn m*(2/3)*(1-B+√B*|z|) ≤ inner u b z := by
    rw [inner_eq hm']
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (balanced_norm hm hm' u (Fin.cons z b : Fin (q+1) → ℝ) hu) (pn_pos m).le)
    rw [mul_assoc, dot_succ,Fin.cons_zero,Fin.tail_cons]
    apply mul_le_mul_of_nonneg_left _ (pn_pos _).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_sqrt_of_sq_le
    have hB : 0 ≤ 1-B := by unfold B; linarith [dot_self_nonneg b,dot_self_nonneg u]
    change B+dot u u+dot b b = 1 at hn
    have hc' := mul_nonneg hB (sq_nonneg (√B-|z|))
    rw [sub_sq,sq_sqrt hb,sq_abs] at hc'
    rw [add_sq,mul_pow,sq_sqrt hb,sq_abs]
    linarith only [hc',hn]
  have hw : (Ex fun x => if total x = 0 then pn m*(2/3)*(1-B+√B*|lin v x|) else 0)
      ≤ common v u b := by
    apply Ex_mono
    intro x
    split_ifs
    · exact hk _
    · exact le_rfl
  refine le_trans ?_ hw
  have hs := on_slice hh' (fun x => pn m*(2/3)*(1-B+√B*|lin v x|))
  change _ ≤ Ex (fun x => if lin (fun _ => 1) x = 0 then _ else 0)
  rw [hs]
  have hsm (f : Slice h → ℝ) : (∑ x, f x) / Fintype.card (Slice h) = sm f := by simp [sm,E]
  rw [hsm]
  rw [sm_mul,sm_add,sm_const,sm_mul]
  simp only [form,lin_zero,add_zero,E_pure] at hc
  rw [mul_assoc (pn h) (pn m),mul_assoc (pn h),mul_assoc (pn m),mul_assoc (pn m)]
  apply mul_le_mul_of_nonneg_left _ (pn_pos _).le
  apply mul_le_mul_of_nonneg_left _ (pn_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add le_rfl
  have hw' := mul_le_mul_of_nonneg_left hc (sqrt_nonneg B)
  change √B * (c*√B) ≤ _ at hw'
  rwa [mul_left_comm,← sq,sq_sqrt hb] at hw'

lemma common_half (hh : 0 < h) (hm : 0 < m) (hh' : Even h) (hm' : Even m)
    (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ) (hv : ∑ i, v i = 0)
    (hu : ∑ i, u i = 0) (hn : dot v v+dot u u+dot b b = 1) :
    pn h*pn m/2 ≤ common v u b := by
  have hb (n : ℕ) (hn : 0 < n) (he : Even n) (w : Fin n → ℝ) (hw : ∑ i, w i = 0) :
      2/3*√(dot w w) ≤ E (fun x y => |form w (0 : Fin 0 → ℝ) x y|) := by
    simpa only [dot_zero_left,add_zero] using balanced_norm hn he w (0 : Fin 0 → ℝ) hw
  have hp := mul_pos (pn_pos h) (pn_pos m)
  rcases le_total (dot v v) (dot u u) with hl|hl
  · apply le_trans _ (common_bound hm hm' hh' v u b hu hn (hb h hh hh' v hv))
    rw [div_eq_mul_one_div, mul_assoc (pn h*pn m) (2/3)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [hl,hn,dot_self_nonneg b]
  rw [common_symm]
  have hs := common_bound hh hh' hm' u v b hv (by linarith only [hn]) (hb m hm hm' u hu)
  rw [mul_comm (pn m) (pn h)] at hs
  apply le_trans _ hs
  rw [div_eq_mul_one_div, mul_assoc (pn h*pn m) (2/3)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith only [hl,hn,dot_self_nonneg b]

end
end Halfspace.Two.Tilt
