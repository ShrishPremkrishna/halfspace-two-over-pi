import Half.SelSinSeries

/-! # The fixed-point Horner evaluation of sine -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section

lemma dpos : 0 < (D:ℝ) := by norm_num [D]

def horPartial (y : ℝ) (k a : ℕ) :=
  (∑ i ∈ range k, sineTerm y i) + sineTerm y k*((a:ℝ)/D)

lemma hor_error (X k a : ℕ) (hx : X ≤ 2*D) (ha : a ≤ D) :
    |(X:ℝ)/D*((sineHor (X*X) k a:ℝ)/D) - horPartial ((X:ℝ)/D) k a| ≤
      2*k/(D:ℝ) := by
  have hd := dpos
  have hy : (X:ℝ)/D ≤ 2 := (div_le_iff₀ hd).mpr (by exact_mod_cast hx)
  have hy' : |(X:ℝ)/D| ≤ 2 := by rwa [abs_of_nonneg (by positivity : 0 ≤ (X:ℝ)/D)]
  induction k generalizing a with
  | zero => simp [horPartial,sineTerm,sineHor]
  | succ k ih =>
    let m := D*D*(2*k+2)*(2*k+3)
    let q := a*(X*X)/m
    have hm : 0 < m := by unfold m D; positivity
    have hq : q ≤ D := by
      apply Nat.div_le_of_le_mul
      calc
        _ ≤ D*((2*D)*(2*D)) := by gcongr
        _ = D*D*2*2*D := by ring
        _ ≤ m*D := by unfold m; gcongr <;> omega
    let y := (X:ℝ)/D
    let r := ((a:ℝ)/D)*(y^2/((2*k+2:ℝ)*(2*k+3)))
    have hr : r = ((a*(X*X):ℕ):ℝ)/m/D := by
      unfold r y m
      push_cast
      field_simp
    have hc : |r-(q:ℝ)/D| ≤ 1/(D:ℝ) := by
      rw [hr,← sub_div,abs_div,abs_of_pos hd,abs_of_nonneg (sub_nonneg.mpr (down_le _ _))]
      apply div_le_div_of_nonneg_right _ hd.le
      linarith only [down_lt (a*(X*X)) m hm]
    have he : horPartial y k (D-q) - horPartial y (k+1) a = sineTerm y k*(r-(q:ℝ)/D) := by
      rw [horPartial,horPartial,sum_range_succ,sine_step,Nat.cast_sub hq]
      unfold r
      field_simp
      ring
    rw [sineHor]
    refine (abs_sub_le _ (horPartial y k (D-q)) _).trans ?_
    have hΔ : |horPartial y k (D-q) - horPartial y (k+1) a| ≤ 2*(1/(D:ℝ)) := by
      rw [he,abs_mul]
      exact mul_le_mul (term_bound hy' k) hc (abs_nonneg _) (by norm_num)
    refine (add_le_add (ih (D-q) (Nat.sub_le _ _)) hΔ).trans_eq ?_
    push_cast
    ring

lemma sine_bound (i : ℕ) (hi : i ≤ 10000) :
    |(sine i:ℝ)/D - sin (π*(i:ℝ)/10000)| ≤ 10000/(D:ℝ) := by
  let j := min i (10000-i)
  have hj : j ≤ 5000 := by unfold j; omega
  let X := j*piL/10000
  have hx : X ≤ 2*D := by unfold X piL D; omega
  have hd := dpos
  have hy : (X:ℝ)/D ≤ 2 := (div_le_iff₀ hd).mpr (by exact_mod_cast hx)
  have hπ : π ≤ ((piL:ℝ)+1)/D := by
    convert pi_bounds.2 using 2
    norm_num [piH,piL]
  have hdist : |(X:ℝ)/D - π*(j:ℝ)/10000| ≤ 2/(D:ℝ) := by
    have h₁ := down_le (j*piL) 10000
    have h₂ := down_lt (j*piL) 10000 (by decide)
    have hj' : (j:ℝ) ≤ 5000 := by exact_mod_cast hj
    change (X:ℝ) ≤ _ at h₁
    change _ < (X:ℝ)+1 at h₂
    push_cast at h₁ h₂
    have hl := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp pi_bounds.1)
      (Nat.cast_nonneg (α := ℝ) j)
    have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).mp hπ)
      (Nat.cast_nonneg (α := ℝ) j)
    apply abs_le.mpr
    constructor <;> field_simp <;> linarith only [hl,hh,h₁,h₂,hj']
  have he : sin (π*(i:ℝ)/10000) = sin (π*(j:ℝ)/10000) := by
    unfold j
    rcases le_total i (10000-i) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,Nat.cast_sub hi]
    push_cast
    rw [show π*(10000-(i:ℝ))/10000 = π-π*i/10000 by ring,sin_pi_sub]
  let a := sineHor (X*X) 13 D
  have hdiv : |(sine i:ℝ)/D - (X:ℝ)/D*((a:ℝ)/D)| ≤ 1/(D:ℝ) := by
    change |((X*a/D:ℕ):ℝ)/D - _| ≤ _
    rw [show (X:ℝ)/D*((a:ℝ)/D) = ((X*a:ℕ):ℝ)/D/D by push_cast; ring,
      abs_sub_comm,← sub_div,abs_div,abs_of_pos hd,abs_of_nonneg (sub_nonneg.mpr (down_le _ _))]
    apply div_le_div_of_nonneg_right _ hd.le
    linarith only [down_lt (X*a) D (by decide)]
  have hh := hor_error X 13 D hx le_rfl
  have hh' : horPartial ((X:ℝ)/D) 13 D = ∑ k ∈ range 14, sineTerm ((X:ℝ)/D) k := by
    rw [horPartial,div_self hd.ne',mul_one,sum_range_succ _ 13]
  rw [hh'] at hh
  rw [he]
  have hs := sine_tail (show 0 ≤ (X:ℝ)/D by positivity) hy
  rw [abs_sub_comm] at hs
  have hc := (abs_sin_sub_sin_le _ _).trans hdist
  refine (abs_sub_le _ ((X:ℝ)/D*((a:ℝ)/D)) _).trans (le_trans (add_le_add hdiv
    ((abs_sub_le _ _ _).trans (add_le_add hh
      ((abs_sub_le _ _ _).trans (add_le_add hs hc))))) ?_)
  norm_num [D]

end
end Halfspace.Two.Sel.Middle
