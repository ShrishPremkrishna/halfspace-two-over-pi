import Half.SelCenterTerm

/-! # Summing the checked gain over the positive axis -/

namespace Halfspace.Two.Sel.Middle
open Real MeasureTheory Finset
noncomputable section

lemma rectangle_sum {f : ℝ → ℝ} {u : ℝ} {j N : ℕ} {c : ℕ → ℝ}
    (hu : 0 < u) (hf : IntegrableOn f (Set.Ioi (j/u)))
    (hc : ∀ i < N, ∀ x : ℝ, ((i+j:ℕ):ℝ)/u < x → x ≤ ((i+j+1:ℕ):ℝ)/u → c i ≤ f x)
    (ht : ∀ x : ℝ, ((N+j:ℕ):ℝ)/u < x → 0 ≤ f x) :
    (∑ i ∈ range N, c i)/u ≤ ∫ x in Set.Ioi (j/u), f x := by
  let t := fun i : ℕ => ((i+j:ℕ):ℝ)/u
  have h₀ (i : ℕ) : (j:ℝ)/u ≤ t i :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_left j i) hu.le
  have hm (i : ℕ) : t i ≤ t (i+1) := by unfold t; gcongr; omega
  have hi (i : ℕ) : IntegrableOn f (Set.Ioc (t i) (t (i+1))) :=
    hf.mono_set (fun _ h => (h₀ i).trans_lt h.1)
  have hs (i : ℕ) (hh : i < N) :
      c i/u ≤ ∫ x in t i..t (i+1), f x := by
    have hx : c i/u = ∫ _x in t i..t (i+1), c i := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold t
      push_cast
      ring
    rw [hx,intervalIntegral.integral_of_le (hm i),intervalIntegral.integral_of_le (hm i)]
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hi i) measurableSet_Ioc ?_
    intro x h
    exact hc i hh x h.1 (by rw [add_right_comm i j 1]; exact h.2)
  have hw := sum_le_sum (s := range N) (fun i hi => hs i (mem_range.mp hi))
  rw [← sum_div,intervalIntegral.sum_integral_adjacent_intervals (a := t)
    (fun i _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le (hm i)).mpr (hi i)),
    show t 0 = j/u by simp [t],intervalIntegral.integral_of_le (h₀ N)] at hw
  rw [← Set.Ioc_union_Ioi_eq_Ioi (h₀ N),setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hf.mono_set Set.Ioc_subset_Ioi_self)
      (hf.mono_set (Set.Ioi_subset_Ioi (h₀ N)))]
  exact hw.trans (le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioi ht))

lemma upper_sum {f : ℝ → ℝ} {u : ℝ} {j N : ℕ} {c : ℕ → ℝ}
    (hu : 0 < u) (hf : IntegrableOn f (Set.Ioi (j/u)))
    (hc : ∀ i < N, ∀ x : ℝ, ((i+j:ℕ):ℝ)/u < x → x ≤ ((i+j+1:ℕ):ℝ)/u → f x ≤ c i)
    (ht : ∀ x : ℝ, ((N+j:ℕ):ℝ)/u < x → f x = 0) :
    (∫ x in Set.Ioi (j/u), f x) ≤ (∑ i ∈ range N, c i)/u := by
  have h := rectangle_sum (c := fun i => -c i) hu hf.neg
    (fun i hi x h₁ h₂ => neg_le_neg (hc i hi x h₁ h₂))
    (fun x hx => by simp [ht x hx])
  simpa [sum_neg_distrib,neg_div,integral_neg] using h

variable {n : ℕ} {a : Fin n → ℝ} {H β : ℝ} {N h b B : ℕ}

theorem origin_sum (ha : Path.Normalized a H β) (hN : 0 < N)
    (hh : (h:ℝ)/1000 ≤ H) (h₀ : 0.20 ≤ H) (hu : H ≤ 0.55)
    (hb : (b:ℝ)/1000 ≤ β) (hB : β ≤ (B:ℝ)/1000) :
    ((sumN (3*N) (rectCode N h b B):ℝ)/E-3*N)/N ≤
      ∫ x in Set.Ioi 0, originAt a 2.8 β (1/(2*H)) x := by
  have hp := ha.positive.trans_le ha.bounds.2
  have hi := origin_int a (by norm_num : (0:ℝ) < 2.8) ha.positive
    (by positivity : 0 < (1:ℝ)/(2*H))
  let c := fun i => (rectCode N h b B i:ℝ)/E-1
  have hr := rectangle_sum (j := 0) (N := 3*N) (u := N) (c := c)
    (f := originAt a 2.8 β (1/(2*H))) (by positivity) (by simpa only [Nat.cast_zero,zero_div] using hi)
    (fun _ _ _ => center_term ha hN hh hu hb hB) (by
      intro x hx
      have hu' : 1/(2*H) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      rw [Nat.add_zero,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by positivity)] at hx
      rw [originAt,ite_eq_right (not_le.mpr (hu'.trans_lt hx)),mul_zero,sub_zero]
      exact mul_nonneg (by unfold reference; positivity) (exp_pos _).le)
  simpa only [c,sumN_cast,sum_sub_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul,
    mul_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,zero_div] using hr

lemma origin_normalize {w : ℕ} (hN : 0 < N)
    (hp : 0 < (w-3*N*E-N*(E/10000000000000000))*Q*A/(E*N*797885)) :
    kappa * (((w-3*N*E-N*(E/10000000000000000))*Q*A/(E*N*797885):ℕ):ℝ)/Q ≤
      ((w:ℝ)/E-3*N)/N := by
  have hq := qpos
  have he := epos
  have h₀ : 3*N*E ≤ w := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le,Nat.zero_sub,zero_mul,zero_mul,Nat.zero_div] at hp
    omega
  refine (div_le_div_of_nonneg_right (mul_le_mul kappa_bounds.2 (down_le _ _)
    (by positivity) (by norm_num)) hq.le).trans ?_
  have h₁ : ((w-3*N*E-N*(E/10000000000000000):ℕ):ℝ) ≤ ((w-3*N*E:ℕ):ℝ) := by
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [Nat.cast_sub h₀] at h₁
  push_cast at h₁ ⊢
  norm_num only [A,Nat.cast_ofNat]
  field_simp
  linarith only [h₁]

theorem origin_credit (ha : Path.Normalized a H β) (hN : 0 < N)
    (hh : (h:ℝ)/1000 ≤ H) (h₀ : 0.20 ≤ H) (hu : H ≤ 0.55)
    (hb : (b:ℝ)/1000 ≤ β) (hB : β ≤ (B:ℝ)/1000)
    (hp : 0 < origin N h b B) :
    kappa * ((origin N h b B:ℝ)/Q) ≤
      ∫ x in Set.Ioi 0, originAt a 2.8 β (1/(2*H)) x := by
  rw [← mul_div_assoc]
  exact (origin_normalize (w := sumN (3*N) (rectCode N h b B)) hN hp).trans
    (origin_sum ha hN hh h₀ hu hb hB)

end
end Halfspace.Two.Sel.Middle
