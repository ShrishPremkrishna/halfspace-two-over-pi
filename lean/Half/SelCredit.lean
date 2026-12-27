import Half.SelFloorSum

/-! # The certified origin credit after paying the integrated floor

The theorem is uniform in the rectangle denominator N and the positive
step between subintervals in thousandths. -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

lemma subintervals {l r step : ℕ} {x : ℝ} (hlr : l < r) (hs : 0 < step)
    (hl : l/1000 ≤ x) (hr : x ≤ r/1000) :
    ∃ k < ceilQ (r-l) step, ((l+step*k:ℕ):ℝ)/1000 ≤ x ∧
      x ≤ ((min (l+step*k+step) r:ℕ):ℝ)/1000 := by
  let m := ceilQ (r-l) step
  have h₀ : 0 < (step:ℝ) := by positivity
  have hm : (r:ℝ) ≤ l + (step:ℝ)*m := by
    have h := (div_le_iff₀ h₀).mp (le_up (r-l) step)
    rw [Nat.cast_sub hlr.le] at h
    unfold m
    linarith only [h]
  have h₁ : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero,add_zero] at hm
    exact (not_le.mpr hlr) (Nat.cast_le.mp hm)
  have aux (n : ℕ) (hn : 0 < n) (hx : x ≤ ((l:ℝ)+step*n)/1000) :
      ∃ k < n, ((l:ℝ)+step*k)/1000 ≤ x ∧ x ≤ ((l:ℝ)+step*k+step)/1000 := by
    induction n with
    | zero => omega
    | succ n ih =>
      push_cast at hx
      rcases le_total (((l:ℝ)+step*n)/1000) x with h|h
      · exact ⟨n,by omega,h,by linarith only [hx]⟩
      by_cases h' : 0 < n
      · obtain ⟨k,hk,hk'⟩ := ih h' h
        exact ⟨k,by omega,hk'⟩
      have hn' : n = 0 := by omega
      subst n
      exact ⟨0,by decide,by simpa using hl,by simpa using hx⟩
  obtain ⟨k,hk,hk₁,hk₂⟩ := aux m h₁ (by linarith)
  refine ⟨k,hk,?_,?_⟩
  · push_cast; exact hk₁
  · rw [Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
    push_cast
    exact le_min hk₂ hr

variable {n : ℕ} {a : Fin n → ℝ} {H β : ℝ} {N h U b B C : ℕ}

theorem credit_box (ha : Path.Normalized a H β) (hN : 0 < N) (h₀ : 200 ≤ h)
    (hh : (h:ℝ)/1000 ≤ H) (hH : H ≤ (U:ℝ)/1000) (hu : U ≤ 550)
    (hb : 40 ≤ b) (hl : (b:ℝ)/1000 ≤ β) (hB : β ≤ (B:ℝ)/1000)
    (hc : C*100 < credit N h U b B) :
    kappa*((C:ℝ)/10000000) ≤ Sel.credit a 2.8 β (1/(2*H)) 1.06 := by
  have h₁ : (200:ℝ) ≤ h := by exact_mod_cast h₀
  have h₂ : (U:ℝ) ≤ 550 := by exact_mod_cast hu
  have h₃ : 200 ≤ U := by exact_mod_cast (show (200:ℝ) ≤ U by linarith)
  have hp : 0 < origin N h b B := by unfold credit at hc; omega
  have ho := origin_credit ha hN hh (by linarith) (by linarith) hl hB hp
  have hw := weak_credit ha hH hB hb hl hu h₃
  rw [Sel.credit]
  refine le_trans ?_ (sub_le_sub ho hw)
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ kappa_pos.le
  have hm : C*100 + weak U b B ≤ origin N h b B := by unfold credit at hc; omega
  have hm' : (C:ℝ)*100 + weak U b B ≤ origin N h b B := by exact_mod_cast hm
  norm_num only [Q,Nat.cast_ofNat]
  linarith only [hm']

structure InBox (d : BoxData) (H β : ℝ) : Prop where
  hlo : d.hlo/1000 ≤ H
  hhi : H ≤ d.hhi/1000
  blo : d.blo/1000 ≤ β
  bhi : β ≤ d.bhi/1000

theorem credit_mesh {d : BoxData} {step : ℕ} (ha : Path.Normalized a H β)
    (hd : validBox d = true) (hi : InBox d H β) (hN : 0 < N) (hs : 0 < step)
    (hc : allN (ceilQ (d.bhi-d.blo) step) (fun k =>
      let b := d.blo + step*k
      decide (credit N d.hlo d.hhi b (min (b+step) d.bhi) > C*100)) = true) :
    kappa*((C:ℝ)/10000000) ≤ Sel.credit a 2.8 β (1/(2*H)) 1.06 := by
  simp only [validBox,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨k,hk,hb,hB⟩ := subintervals (step := step) (by omega : d.blo < d.bhi) hs hi.blo hi.bhi
  have hh := (allN_iff _ _).mp hc k hk
  exact credit_box ha hN (by omega) hi.hlo hi.hhi (by omega) (by omega) hb hB (of_decide_eq_true hh)

theorem budget_credit {d : BoxData} (ha : Path.Normalized a H β)
    (hd : validBox d = true) (hi : InBox d H β) (hc : budgets d C = true) :
    kappa*((C:ℝ)/10000000) ≤ Sel.credit a 2.8 β (1/(2*H)) 1.06 :=
  credit_mesh ha hd hi (budgetN_pos d) (budgetStep_pos d) hc

end
end Halfspace.Two.Sel.Middle
