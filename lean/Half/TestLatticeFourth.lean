import Half.TestMassBound

/-! # Quartic correction for a lattice projection

Non-unit entries of a lattice vector cause no difficulty. Two weighted
Cauchy inequalities use only that its one-norm is at most its mass.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {m : Fin n → ℤ}

lemma lattice_fourth (m : Fin n → ℤ) (w : Fin n → ℝ) :
    dot w (vec m) ^ 4 ≤ mass m ^ 3 * ∑ i, w i ^ 4 := by
  let v := fun i => |vec m i|
  have hm : ∑ i, v i ≤ mass m := by
    rw [mass,dot_self_eq]
    apply sum_le_sum
    intro i _
    by_cases h : m i = 0
    · simp [v,vec,h]
    have hh : 1 ≤ v i := by unfold v vec; exact_mod_cast Int.one_le_abs h
    rw [← sq_abs]
    change v i ≤ v i ^ 2
    nlinarith
  have hc : dot w (vec m)^2 ≤ (∑ i, v i) * (∑ i, v i*w i^2) := by
    have he := sum_mul_sq_le_sq_mul_sq univ (fun i => √(v i)) (fun i => √(v i) * |w i|)
    have hv (i : Fin n) : 0 ≤ v i := abs_nonneg _
    simp only [← mul_assoc,mul_self_sqrt (hv _),sq_sqrt (hv _),mul_pow,sq_abs] at he
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans he
    rw [dot]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => by
      rw [abs_mul,mul_comm])
  have hs := sum_mul_sq_le_sq_mul_sq univ v (fun i => w i ^ 2)
  have he : (∑ i, v i ^ 2) = mass m := by simp [v,mass,dot_self_eq]
  rw [he] at hs
  simp only [← pow_mul] at hs
  have hp : 0 ≤ mass m := dot_self_nonneg _
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hc 2).trans ?_
  rw [mul_pow,show mass m ^ 3 = mass m ^ 2*mass m by ring,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hm 2)
    hs (sq_nonneg _) (sq_nonneg _)

def fourthDistance (u : Fin n → ℝ) :=
  distanceSq u + (∑ i, (u-π • vec (nearest u)) i ^ 4)/6

lemma fourth_distance (u : Fin n → ℝ) : |phi u| ≤ exp (-(fourthDistance u)/2) := by
  have hh (i : Fin n) : |cos (u i)| ≤ exp (-(dpi (u i))^2/2 - dpi (u i)^4/12) := by
    rw [abs_cos_dpi]
    exact cos_le_quartic' (by rw [abs_of_nonneg (dpi_nonneg _)]; exact dpi_le _)
  rw [phi,abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hh i)).trans_eq ?_
  rw [← exp_sum,sum_sub_distrib,← sum_div,← sum_div,sum_neg_distrib,fourthDistance,distance_eq]
  have he (i : Fin n) : dpi (u i)^4 = (u-π • vec (nearest u)) i ^ 4 :=
    Even.pow_abs (by decide) _
  simp only [he]
  congr 1
  ring

lemma distance_le_fourth (u : Fin n → ℝ) : distanceSq u ≤ fourthDistance u :=
  le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => by positivity) (by norm_num))

lemma fourth_projection {B : Fin n → ℝ} {j D E Q : ℝ} (hj : 0 < j)
    (hm : mass (nearest B) = j) (hQ : Q ≤ dot B B)
    (hu : dot B (vec (nearest B)) ≤ (Q+3.14159^2*j-E)/(2*3.141593))
    (hE : E ≤ Q)
    (h : 6*j^3*(2*3.141593)^4*(D-E) ≤ (max 0 (3.14159^2*j+E-Q))^4) :
    D ≤ fourthDistance B := by
  let m := nearest B
  let w := B-π • vec m
  have he : dot (vec m) (vec m) = j := hm
  have hp := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14159) (by linarith [pi_gt_d6] : 3.14159 ≤ π) 2) hj.le
  rw [le_div_iff₀ (by norm_num)] at hu
  have ht : E ≤ distanceSq B := by
    change E ≤ dot w w
    unfold w
    rw [dot_sub_self,dot_smul_right,dot_smul_left,dot_smul_right,he]
    rcases le_total 0 (dot B (vec m)) with ha|ha
    · change dot B (vec m) * _ ≤ _ at hu
      linarith only [hu,hQ,hp,mul_le_mul_of_nonneg_right pi_lt_d6.le ha]
    linarith only [hE,hQ,mul_nonpos_of_nonneg_of_nonpos pi_pos.le ha,mul_nonneg (sq_nonneg π) hj.le]
  have hw : max 0 (3.14159^2*j+E-Q) ≤ 2*3.141593*|dot w (vec m)| := by
    refine max_le (by positivity) ?_
    have ha := neg_le_abs (dot w (vec m))
    rw [show dot w (vec m) = dot B (vec m) - π*j by rw [show w = B-π • vec m from rfl,
      dot_sub_left,dot_smul_left,he]] at ha ⊢
    change dot B (vec m) * _ ≤ _ at hu
    linarith only [ha,hu,mul_le_mul_of_nonneg_right pi_gt_d6.le hj.le,hj]
  have hs := h.trans (pow_le_pow_left₀ (le_max_left _ _) hw 4)
  rw [mul_pow (2*3.141593),Even.pow_abs (by decide : Even (4:ℕ))] at hs
  have hc := lattice_fourth m w
  rw [show mass m = j from hm] at hc
  have hf := hs.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have hg : D-E ≤ (∑ i, w i ^ 4)/6 := by
    apply le_of_mul_le_mul_left _ (show 0 < 6*j^3*(2*3.141593)^4 by positivity)
    linarith only [hf]
  change D ≤ distanceSq B + (∑ i, w i ^ 4)/6
  linarith only [hg,ht]

end
end Halfspace.Two.Test
