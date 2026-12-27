import Half.FlatPairs
import Half.FlatRound
import Half.YaLength

/-! # Exclude every direction close to an integer pair -/

namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

lemma signed_le {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (x y : ℝ) :
    |x*s+y*t| ≤ |x|+|y| := by
  refine (abs_add_le _ _).trans ?_
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> simp

lemma close_mixed (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0)
    (hf : Deficit a b (√0.51)) (i : Fin n) (j : Fin q)
    (h : 0.962*√(2-1/(n:ℝ)) ≤ |a i| + |b j|) :
    False := by
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have h₁ : 0 < 2-1/(n:ℝ) := by rw [sub_pos,div_lt_iff₀ h₀]; linarith
  have hA : 0.69 ≤ 1/√(2-1/(n:ℝ)) := by
    rw [le_div_iff₀ (sqrt_pos.mpr h₁)]
    nlinarith [sq_sqrt h₁.le, show (0:ℝ) ≤ 1/n by positivity]
  have hB : 0.20 ≤ m0 n/2 - 1/(2*((n:ℝ)-1)) := by
    have h' : 1/(2*((n:ℝ)-1)) ≤ 0.1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith [m0_lb (show 10 ≤ n by omega)]
  obtain ⟨s,hs,hs'⟩ := pick_sign (a i)
  obtain ⟨t,ht,ht'⟩ := pick_sign (b j)
  have hx := hf.large (mixed_data (by omega) he i j hs ht) hn he hA hB
    (limited_mixed (by omega) he hs ht (by norm_num))
  rw [unitC_dot ha,dot_at,hs',ht'] at hx
  exact hx.not_ge (h.trans (le_abs_self _))

lemma close_slice (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0)
    (hf : Deficit a b (√0.51)) (i j : Fin n) (hij : i ≠ j) (s t : ℝ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h : 0.962*√(2-(s+t)^2/n) ≤ |a i*s + a j*t|) :
    False := by
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  by_cases hst : s = t
  · have hp : 0.962*√(2-4/(n:ℝ)) ≤ |a i + a j| := by
      rw [show (s+t)^2 = 4 by grind, ← hst, ← add_mul, abs_mul, show |s| = 1 by
        rcases hs with rfl|rfl <;> norm_num, mul_one] at h
      exact h
    have hB : 0.20 ≤ (n:ℝ)*m0 (n-2)/(2*(n-1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (m0_lb (show 10 ≤ n-2 by omega)) (show 0 ≤ (n:ℝ) by positivity)]
    have hx := hf.large (same_data (by omega) he hij) hn he
      (by linarith [m0_lb (show 10 ≤ n by omega)]) hB (limited_same (by omega) he (by norm_num))
    rw [dot_zero_right, add_zero, dot_add_right, unitC_dot ha, unitC_dot ha, mul_one, mul_one] at hx
    exact hx.not_ge hp
  · have hp : 0.962*√2 ≤ |a i - a j| := by
      rw [show t = -s by grind, add_neg_cancel, zero_pow (by norm_num), zero_div, sub_zero,
        mul_neg, ← sub_eq_add_neg, ← sub_mul, abs_mul, show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,
        mul_one] at h
      exact h
    have hA : 0.69 ≤ (n:ℝ)/(√2*(n-1)) := by
      rw [le_div_iff₀ (by positivity)]
      have h' : √2 ≤ 1.42 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith [mul_le_mul_of_nonneg_right h' h₁.le]
    have hx := hf.large (opposite_data hn he hij) hn he hA le_rfl
      (limited_opposite (by omega) he (by norm_num))
    rw [dot_zero_right, add_zero, dot_sub_right, unitC_dot ha, unitC_dot ha, mul_one, mul_one] at hx
    exact hx.not_ge hp

theorem pair_close (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (hv : dot a a + dot b b = 1)
    (hf : Deficit a b (√0.51)) (l : Fin n → ℤ) (k : Fin q → ℤ)
    (h2 : (∑ i, (l i : ℝ)^2) + (∑ i, (k i : ℝ)^2) = 2) (r : ℝ)
    (hr : dot (a - r • (fun i => (l i : ℝ) - (∑ j, (l j : ℝ)) / n))
              (a - r • (fun i => (l i : ℝ) - (∑ j, (l j : ℝ)) / n)) +
          dot (b - r • (fun i => (k i : ℝ))) (b - r • (fun i => (k i : ℝ))) ≤ 2.4 * 0.031) :
    False := by
  have hh := close_proj (by omega) ha hv (fun i => (l i : ℝ)) (fun i => (k i : ℝ))
    (by simpa only [dot_self_eq] using h2) r hr
  obtain ⟨i,j,s,t,hij,hs,ht,h⟩ := extract_two (Sum.elim l k) (by simpa [Fintype.sum_sum_type] using h2)
  have hsum := h (Sum.elim (fun _ => 1) (fun _ => 0))
  have hdot := h (Sum.elim a b)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, sum_const_zero, add_zero] at hsum hdot
  unfold dot at hh
  rw [hsum, hdot] at hh
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, add_zero, zero_add] at hh
  · exact close_slice hn he ha hf i j (fun e => hij (by rw [e])) s t hs ht hh
  · rw [show s^2 = 1 by grind] at hh
    exact close_mixed hn he ha hf i j (hh.trans (signed_le hs ht _ _))
  · rw [show t^2 = 1 by grind,add_comm (b i*s)] at hh
    exact close_mixed hn he ha hf j i (hh.trans (signed_le ht hs _ _))
  · rw [zero_pow (by norm_num),zero_div,sub_zero] at hh
    have hA : 0.69 ≤ 1/√2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hB : 0.20 ≤ m0 n/2 := by linarith [m0_lb (show 10 ≤ n by omega)]
    obtain ⟨u,hu,hu'⟩ := pick_sign (b i)
    obtain ⟨v,hv',hv''⟩ := pick_sign (b j)
    have hx := hf.large (free_data (by omega) he (show i ≠ j from fun e => hij (by rw [e])) hu hv')
      hn he hA hB (limited_free he hu hv' (by norm_num))
    rw [dot_zero_right,zero_add,dot_add_right,dot_at,dot_at,hu',hv''] at hx
    exact hx.not_ge ((hh.trans (signed_le hs ht _ _)).trans (le_abs_self _))

theorem Deficit.large_false (hw : Deficit a b (√0.51)) (hn : 12 ≤ n) (he : Even n) : False := by
  have ha := hw.center
  have hv := hw.unit
  obtain ⟨l, k, h⟩ := phase_round hn he ha hv hw
  obtain ⟨l', heq, hl⟩ := recenter (by omega : 0 < n) l
  let d := scale n (dot a a)
  let u := fun i => a i / d - ((l i : ℝ) - (∑ j, (l j : ℝ)) / n) / 2
  let v := fun i => b i / d - (k i : ℝ) / 2
  have hr : Residue a b d l' k u v := by
    refine ⟨?_, ?_, h⟩
    · rw [heq]
      funext i
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, centerZ]
      ring
    · funext j
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, liftZ]
      ring
  have hd : 0 < d := scale_pos (by omega) (dot_self_nonneg _)
  have herr := err_mean hd (large_inverse hn he ha hv hw)
  obtain ⟨hp, hs⟩ := residue_small hr hn he ha herr
  have h2 := length_two hr hn he ha hv rfl hl hs hp
  have h3 := projected_close hr hn he ha hv rfl hs
  exact pair_close hn he ha hv hw l' k h2 (d/2) h3

lemma large_target (hn : 12 ≤ n) (he : Even n) :
    2 / π < pn n ^ 2 * (n + (√0.51)^2) := by
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 0.51)]
  rcases hn.eq_or_lt with hn | hn
  · subst n
    apply lt_of_le_of_lt (show 2 / π ≤ (2 : ℝ)/3.14159265 from
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20]))
    norm_num [pn,Nat.choose]
  apply lt_of_le_of_lt (pn_wallis he (by omega))
  rw [mul_comm (pn n ^ 2)]
  apply mul_lt_mul_of_pos_right _ (pow_pos (pn_pos _) _)
  have hn' : (12:ℝ) < n := by exact_mod_cast hn
  have hp : 1 / (8*(n:ℝ)+4) < 0.01 := by rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

end
end Halfspace.Y
