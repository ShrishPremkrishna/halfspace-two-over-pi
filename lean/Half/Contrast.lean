import Half.BlockTilt
import Half.CommonSlices

/-! # Project the heavy sum perpendicular to the block -/
namespace Halfspace.Two.Tilt
open Real Finset G Y Y.Matching
noncomputable section
variable {h m q : ℕ} {s : ℝ}

def contrast (h m q : ℕ) (s : ℝ) :=
  grouped q (fun _ : Fin h => s*m/(4*h+m : ℝ))
    (fun _ : Fin m => -s*2*h/(4*h+m : ℝ))

lemma contrast_dot (V : Fin (h+m+q) → ℝ) :
    dot (contrast h m q s) V = s*m/(4*h+m : ℝ)*(∑ i, front h (front (h+m) V) i) +
      -s*2*h/(4*h+m : ℝ)*(∑ i, back h (front (h+m) V) i) := by
  rw [contrast,grouped_dot]
  simp only [dot,← mul_sum]

lemma contrast_perp : dot (mixed h m q) (contrast h m q s) = 0 := by
  simp only [dot_mixed,contrast,grouped,front_append,back_append,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma contrast_unit (hh : 0 < h) (hs : s^2*h*m = 4*h+m) :
    dot (contrast h m q s) (contrast h m q s) = 1 := by
  rw [contrast_dot]
  simp only [contrast,grouped,front_append,back_append,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  linarith only [congrArg (fun z => z*(4*h+m : ℝ)) hs,hs]

lemma contrast_lin (hh : 0 < h) (x : Cube h) (y : Cube m) (z : Cube q) :
    lin (contrast h m q s) (triple x y z) =
      s*(total x-2*h/(4*h+m:ℝ)*value x y) := by
  rw [lin_triple]
  simp only [contrast,grouped,front_append,back_append,lin_zero,add_zero]
  simp only [value,total,lin,← mul_sum,one_mul]
  field_simp
  ring

lemma contrast_slope (hh : 0 < h) :
    slope (mixed h m q) (contrast h m q s) =
      s*(offMean h m-2*h*twoMean h m/(4*h+m : ℝ)) + |s| * tieFirst h m := by
  rw [G.slope,triple_mean (h := h) (k := m),triple_mean (h := h) (k := m) (q := q)
    (fun x => |lin (contrast h m q s) x| * (if lin (mixed h m q) x = 0 then 1 else 0))]
  simp only [lin_mixed,contrast_lin hh,Ex_const]
  congr 1
  · rw [offMean,twoMean,block_formula,block_formula,mul_div_right_comm (2*(h:ℝ)) (Ex _) (4*h+m:ℝ),← Ex_mul_left,
      ← Ex_sub,← Ex_mul_left]
    apply Ex_congr
    intro x
    rw [← Ex_mul_left,← Ex_sub,← Ex_mul_left]
    apply Ex_congr
    intro y
    rw [← sign_mul_abs' (value x y)]
    ring
  · rw [tieFirst,block_formula,← Ex_mul_left]
    apply Ex_congr
    intro x
    rw [← Ex_mul_left]
    apply Ex_congr
    intro y
    split_ifs with h <;> simp [h,abs_mul]

lemma common_zero (hh : 0 < h) (he : Even h) (hm : Even m) :
    ∃ x, lin (mixed h m q) x = 0 ∧ lin (contrast h m q s) x = 0 := by
  obtain ⟨x,hx⟩ := total_exists (Nat.div_le_self h 2)
  obtain ⟨y,hy⟩ := total_exists (Nat.div_le_self m 2)
  have h0 : 2*((h/2:ℕ):ℝ) = h := by exact_mod_cast Nat.mul_div_cancel' he.two_dvd
  have h1 : 2*((m/2:ℕ):ℝ) = m := by exact_mod_cast Nat.mul_div_cancel' hm.two_dvd
  exact ⟨triple x y (fun _ => true),by simp [lin_mixed,contrast_lin hh,value,hx,hy,h0,h1]⟩

lemma centered_cancel (v : Fin h → ℝ) (u : Fin m → ℝ) (hv : ∑ i, v i = 0)
    (hu : ∑ i, u i = 0) (f : ℝ → ℝ → ℝ) :
    (Ex fun x => Ex fun y => f (total x) (value x y)*(lin v x+lin u y)) = 0 := by
  rw [← ex_shuffle₂]
  simp only [value,shuffled_total,avg_mul,avg_add,avg_const,avg_lin,μ,hv,hu,
    zero_div,zero_mul,add_zero,mul_zero,Ex_const]

lemma remainder_eq (hh : 0 < h) (hs : s ≠ 0) (T : Fin (h+m+q) → ℝ)
    (hv : ∑ i, front h (front (h+m) T) i = 0) (hu : ∑ i, back h (front (h+m) T) i = 0) :
    remainder (mixed h m q) (contrast h m q s) T =
      common (front h (front (h+m) T)) (back h (front (h+m) T)) (back (h+m) T) := by
  let v := front h (front (h+m) T)
  let u := back h (front (h+m) T)
  let b := back (h+m) T
  let f := fun a w => Real.sign w + if w = 0 then Real.sign (s*a) else 0
  have h0 := centered_cancel v u hv hu f
  rw [remainder,← Ex_add,triple_mean (h := h) (k := m),← zero_add (common _ _ _)]
  conv_rhs => lhs; rw [← h0]
  rw [common,← Ex_add]
  apply Ex_congr
  intro x
  have hy (p : Prop) [Decidable p] (g : Cube m → ℝ) :
      (if p then Ex g else 0) = Ex (fun y => if p then g y else 0) := by split <;> simp_all
  rw [hy,← Ex_add]
  apply Ex_congr
  intro y
  simp only [lin_mixed,contrast_lin hh,lin_triple T]
  change (Ex fun z => Real.sign (value x y) * (lin v x+lin u y+lin b z) +
    (if value x y = 0 then Real.sign (s*(total x-2*h/(4*h+m:ℝ)*value x y)) *
      (lin v x+lin u y+lin b z) + |lin v x+lin u y+lin b z| *
      (if s*(total x-2*h/(4*h+m:ℝ)*value x y) = 0 then 1 else 0) else 0)) = _
  by_cases hw : value x y = 0
  · have hi : total x = 0 ↔ total y = 0 := by unfold value at hw; constructor <;> intro <;> linarith
    by_cases hx : total x = 0
    · simp only [hw,hx,hi.mp hx,f,mul_zero,sub_zero,Real.sign_zero,zero_mul,ite_true,
        mul_one,zero_add,add_zero,shifted,v,u,b]
    · simp only [hw,hx,mt hi.mpr hx,f,mul_zero,sub_zero,Real.sign_zero,zero_mul,
        ite_true,ite_false,add_zero,zero_add,mul_eq_zero,hs,or_self,Ex_mul_left,
        Ex_add,mean_lin,Ex_const]
  · have hx : ¬ (total x = 0 ∧ total y = 0) := by
      rintro ⟨hx,hy⟩; apply hw; simp [value,hx,hy]
    simp only [f,hw,ite_false,add_zero,Ex_mul_left,Ex_add,mean_lin,Ex_const]
    split_ifs <;> simp_all

end
end Halfspace.Two.Tilt
