import Half.SelCenterScale

/-! # Origin rectangle in the actual integer checker -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {H β x : ℝ} {N h b B i : ℕ}

lemma origin_lower_one (ha : Path.Normalized a H β) (hx : 0 < x) :
    -1 ≤ originAt a 2.8 β (1/(2*H)) x := by
  have hn : 0 < normal x := exp_pos _
  by_cases hu : x ≤ 1/(2*H)
  · have hd : HigherFit a x 0 := by
      refine ⟨le_rfl,0,0,0,0,?_,?_,?_,?_,?_⟩
      all_goals first | exact sum_nonneg (fun i _ => by positivity) | simp [higher]
    obtain ⟨h₀,h₁⟩ := product_origin ha hx hu hd
    have hl : product a x ≤ normal x :=
      h₁.trans (mul_le_of_le_one_right hn.le (exp_le_one_iff.mpr (by
        rw [neg_nonpos]; positivity)))
    have hh : product a x ≤ 1 :=
      hl.trans (exp_le_one_iff.mpr (by rw [neg_mul,neg_nonpos]; positivity))
    have hq := ha.positive
    have hc : correction (β*x/2.8)/2.8^2 ≤ 1 :=
      (div_le_one (by norm_num)).mpr ((correction_le (by positivity)).trans (by norm_num))
    rw [origin_split (by norm_num) hq hx hu]
    have h₂ := sub_nonneg.mpr ((div_le_one hn).mpr hl)
    linarith only [mul_le_mul hc hh h₀ zero_le_one, show
      0 ≤ 2*normal x/(π*x)^2*((1-product a x/normal x)/β^2) by positivity]
  rw [originAt,ite_eq_right hu,mul_zero,sub_zero]
  exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by unfold reference; positivity)

def extra (z h b : ℕ) := extraLog z (moment h b 3) (moment h b 4) (moment h b 5) (moment h b 6)

lemma extra_fit (ha : Path.Normalized a H β) (hh : (h:ℝ)/1000 ≤ H) (hu : H ≤ 0.55)
    (hb : (b:ℝ)/1000 ≤ β) {z : ℕ} (hz : (z:ℝ)/E ≤ (π*x)^2) :
    HigherFit a x ((extra z h b:ℝ)/E) := by
  have he := epos
  refine ⟨by positivity,_,_,_,_,moment_code ha hh hb hu 1,moment_code ha hh hb hu 2,
    moment_code ha hh hb hu 3,moment_code ha hh hb hu 4,(extra_code z _ _ _ _).trans ?_⟩
  unfold higher
  gcongr

lemma correction_code (ha : Path.Normalized a H β) (hN : 0 < N) (hb : (b:ℝ)/1000 ≤ β)
    (hx : (i:ℝ)/N < x) (hu : x ≤ 1/(2*H)) :
    correction (β*x/2.8)/2.8^2 ≤ (corr (b*i*10000/(2800*N)):ℝ)/E := by
  have hp := ha.positive
  have hh := hp.trans_le ha.bounds.2
  have hx' := lt_of_le_of_lt (by positivity : 0 ≤ (i:ℝ)/N) hx
  apply corr_up (by positivity)
  · have h₁ := (le_div_iff₀ (by positivity : 0 < 2*H)).mp hu
    have h₂ := mul_le_mul_of_nonneg_right ha.bounds.2 hx'.le
    have h₃ : β*x ≤ 1/2 := by linarith
    field_simp; linarith only [mul_le_mul_of_nonneg_left h₃ pi_pos.le,pi_lt_four]
  · refine (div_le_div_of_nonneg_right (down_le _ _) (by norm_num : (0:ℝ) ≤ 10000)).trans ?_
    push_cast
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul hb hx.le (by positivity) hp.le) (by norm_num : (0:ℝ) ≤ 2.8))
    field_simp
    ring

def rectCode (N h b B i : ℕ) :=
  centerTerm N h b B (moment h b 3) (moment h b 4) (moment h b 5) (moment h b 6) i

theorem center_term (ha : Path.Normalized a H β) (hN : 0 < N)
    (hh : (h:ℝ)/1000 ≤ H) (hu : H ≤ 0.55)
    (hb : (b:ℝ)/1000 ≤ β) (hB : β ≤ (B:ℝ)/1000)
    (hx : (i:ℝ)/N < x) (hx' : x ≤ ((i+1:ℕ):ℝ)/N) :
    (rectCode N h b B i:ℝ)/E - 1 ≤ originAt a 2.8 β (1/(2*H)) x := by
  have he := epos
  have hp := ha.positive.trans_le ha.bounds.2
  have hx₀ := lt_of_le_of_lt (by positivity : 0 ≤ (i:ℝ)/N) hx
  let z := y2lo i N
  let y := y2hi (i+1) N
  let d := extra z h b
  let p := fun v : ℕ => if 2*h*i ≥ 1000*N then 0 else expo true ((z*z/E)*v*v/(12*A)+d)
  let c := corr (b*i*10000/(2800*N))
  have hz : (z:ℝ)/E ≤ (π*x)^2 :=
    (y2_enclose hN).1.trans (by gcongr)
  have hy : (π*x)^2 ≤ (y:ℝ)/E :=
    le_trans (by gcongr) (y2_enclose hN).2
  have hval : 2*((expo false (ceilQ y 2):ℝ)/E)*max (1-(p B:ℝ)/E) 0/
      ((y:ℝ)/E*((B:ℝ)/1000)^2) - (c:ℝ)/E*((expo true (z/2):ℝ)/E)*((p b:ℝ)/E) ≤
      originAt a 2.8 β (1/(2*H)) x := by
    refine origin_rectangle (d := (d:ℝ)/E) ha (by norm_num) hx₀ (by positivity) hb hB hy
      (gauss_end hy) (gauss_start hz) (by positivity) (by positivity) (by positivity) ?_
    intro hin
    have hm : ¬2*h*i ≥ 1000*N := by
      intro hm
      have hn : (1000:ℝ)*N ≤ 2*h*i := by exact_mod_cast hm
      have hh' := (lt_div_iff₀ (by positivity : 0 < 2*H)).mp (hx.trans_le hin)
      have h₁ := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (i:ℝ))
      field_simp at hh'
      linarith only [hh',hn,h₁]
    simp only [p,ite_eq_right hm]
    exact ⟨extra_fit ha hh hu hb hz,quartic_up hz B d,quartic_up hz b d,
      correction_code ha hN hb hx hin⟩
  exact center_cut ((sub_le_sub (gain_code _ _ _ _) (loss_code _ _ _)).trans hval)
    (origin_lower_one ha hx₀)

end
end Halfspace.Two.Sel.Middle
