import Half.MixedReduce

/-! # Sufficient tests for genuinely mixed blocks -/
namespace Halfspace.Two
open Real Finset
noncomputable section

/-- Assemble an absolute-moment test at any outer radius, including a
radius chosen independently of the actual length of the perturbation. -/
theorem mixed_radial_at {r : ℝ} {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m)
    {t Y : ℝ} (ht : r ≤ t) (hy : G.SlopeBound h m Y)
    (hs : √((4*h+m+t^2)*(2/π)) < G.twoMean h m + t*Y) : MixedAt h m r := by
  intro q v δ hv ho hδ hδ' hf
  have ht' := hδ.le.trans (hδ'.trans ht)
  have htest := G.switch_test hf hv ho hδ ht' (r := 1)
    (fun x => ⟨1, by rw [lin_add,lin_smul,one_mul], by simpa using hδ'.trans ht⟩)
  rw [G.mixed_norm, G.mixed_mean, one_pow,one_mul,one_mul] at htest
  push_cast at htest
  have hbound := mul_le_mul_of_nonneg_left (G.mixed_slope hh (by omega) hy v hv ho) ht'
  by_contra! hw
  exact hs.not_ge ((add_le_add le_rfl hbound).trans (htest.trans
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw (by positivity)))))

theorem mixed_radial {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m)
    {t Y : ℝ} (ht : twoRadius (4*h+m) ≤ t) (hy : G.SlopeBound h m Y)
    (hs : √((4*h+m+t^2)*(2/π)) < G.twoMean h m + t*Y) : MixedWin h m :=
  mixed_radial_at hh hm ht hy hs

section Reserve
variable {ι : Type*} [Fintype ι]

/-- Hölder in the form needed for the residual matched energy.
The inequality is homogeneous in the number of samples. -/
lemma matched_holder (Y : ι → ℝ) (hy : ∀ i, 0 ≤ Y i) :
    (∑ i, Y i)^3 ≤ (∑ i, √(Y i))^2 * ∑ i, (Y i)^2 := by
  have hs : 0 ≤ ∑ i, Y i := sum_nonneg fun i _ => hy i
  rcases hs.eq_or_lt with he|hp
  · rw [← he, zero_pow (by decide)]
    positivity
  have h₁ := sum_mul_sq_le_sq_mul_sq univ (fun i => √(√(Y i)))
    (fun i => √(√(Y i)) * √(Y i))
  have h₂ := sum_mul_sq_le_sq_mul_sq univ (fun i => √(Y i)) Y
  have h (x : ℝ) (hx : 0 ≤ x) : √(√x) * (√(√x)*√x) = x := by
    rw [← mul_assoc,mul_self_sqrt (sqrt_nonneg _),mul_self_sqrt hx]
  simp only [fun i => h (Y i) (hy i),mul_pow,sq_sqrt (sqrt_nonneg _),fun i => sq_sqrt (hy i)] at h₁ h₂
  apply le_of_mul_le_mul_left _ hp
  have hh := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  rw [mul_pow] at hh
  have h3 := hh.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  linarith only [h3]

/-- Reserve one signed component before applying Hölder to the remaining
squared norm Y. For one heavy sign, use u = sqrt(1-q) times its triple
coefficient. This allows cancellation in the variance of Y. -/
theorem reserve_component (u Y : ι → ℝ) (hy : ∀ i, 0 ≤ Y i) :
    (∑ i, u i)^2 + (∑ i, Y i)^3 / (∑ i, Y i^2) ≤
      (∑ i, √(u i^2 + Y i))^2 := by
  let a := ∑ i, u i
  let b := ∑ i, √(Y i)
  let c := ∑ i, √(u i^2 + Y i)
  have h (i : ι) : a*u i + b*√(Y i) ≤ √(a^2+b^2)*√(u i^2+Y i) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (add_nonneg (sq_nonneg _) (hy i))]
    linarith only [sq_nonneg (a*√(Y i)-b*u i),congrArg (fun z => a^2*z) (sq_sqrt (hy i)),
      congrArg (fun z => b^2*z) (sq_sqrt (hy i))]
  have ht : a^2 + b^2 ≤ c^2 := by
    have hh := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
    change a*a+b*b ≤ √(a^2+b^2)*c at hh
    have hn := add_nonneg (sq_nonneg a) (sq_nonneg b)
    rcases hn.eq_or_lt with he|hp
    · rw [← he]; exact sq_nonneg _
    apply le_of_mul_le_mul_left _ hp
    have hs := pow_le_pow_left₀ (by nlinarith [sq_nonneg a,sq_nonneg b]) hh 2
    rw [mul_pow (√(a^2+b^2)),sq_sqrt hp.le] at hs
    linarith only [hs]
  apply le_trans _ ht
  apply add_le_add le_rfl
  have hn : 0 ≤ ∑ i, Y i^2 := by positivity
  rcases hn.eq_or_lt with he|hp
  · rw [← he,div_zero]; exact sq_nonneg _
  exact (div_le_iff₀ hp).mpr (matched_holder Y hy)

end Reserve

/-- Four possible rows after fixing the heavy sign. This replaces the
ray enumeration at m = 4 by concentrating the excess over the free norm. -/
lemma four_rows (u : Fin 4 → ℝ) (f c : ℝ) (hf : 0 ≤ f)
    (hc : (∑ i, u i) = 4*c)
    (hn : (∑ i, u i^2)/4-c^2/2+2*f^2 = 1) :
    0.38 < (∑ i, max f |u i|)/4 - |c|/4 := by
  let b := (∑ i, max f |u i|)/4
  let t := fun i => max f |u i| - f
  have ht (i) : 0 ≤ t i := sub_nonneg.mpr (le_max_left _ _)
  have hs : (∑ i, t i) = 4*(b-f) := by
    simp only [t,b,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have hbf : f ≤ b := by linarith [sum_nonneg (s := univ) (fun i _ => ht i)]
  have hb : |c| ≤ b := by
    have h := (abs_sum_le_sum_abs u univ).trans (sum_le_sum fun i _ => le_max_right f |u i|)
    rw [hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at h
    unfold b
    linarith
  have hp (i) : u i^2 ≤ (4*(b-f)+2*f)*t i + f^2 := by
    have hl := single_le_sum (s := univ) (f := t) (fun i _ => ht i) (mem_univ i)
    rw [hs] at hl
    have h : |u i| ≤ t i + f := by unfold t; rw [sub_add_cancel]; exact le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right hl (ht i),
      pow_le_pow_left₀ (abs_nonneg _) h 2, sq_abs (u i)]
  have hsum := sum_le_sum (s := univ) fun i _ => hp i
  rw [sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul] at hsum
  push_cast at hsum
  have hbound : 1 ≤ 4*b^2 - c^2/2 := by
    linarith only [hn,hsum,mul_nonneg hf (sub_nonneg.mpr hbf),sq_nonneg f]
  have hb0 : 0.5 ≤ b := by nlinarith [sq_nonneg c]
  change 0.38 < b - |c|/4
  rcases le_or_gt |c| (0.9*b) with h|h
  · linarith
  have hb1 : 0.51 ≤ b := by
    nlinarith [sq_abs c,pow_le_pow_left₀ (by linarith) h.le 2]
  linarith

end
end Halfspace.Two
