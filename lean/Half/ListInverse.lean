import Half.ListAuxCheck
import Half.ListLight

/-! # Use the auxiliary only on the unrotated direction

The two conditional cosine bounds use the smaller threshold from the
group sum. The rotated direction keeps its own support comparison. -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {k : Fin n → ℤ}
  {c : Mix} {p : LightPlan} {z y : ℝ}

lemma mixed_low (hw : Matches w g) (hc : Mix.check g c = true)
    (h : LightBounds (block w) z y) (hf : ¬ Stable (block w) 0.70) :
    ∃ v, Low (block w) v y ∧ absMean (block w) v < (c.Y:ℝ)/c.T := by
  unfold Stable at hf
  push Not at hf
  obtain ⟨u,ho,hu,hs,hbad⟩ := hf
  have hn : u ≠ 0 := by
    rintro rfl
    rw [add_zero] at hs
    exact h.nonzero.ne' (prob_zero hs)
  have hp := hat_pos hn
  have hd : √(dot u u) ≤ 0.70 := (sqrt_le_iff).mpr ⟨by norm_num, hu⟩
  have he : √(dot u u) • hat u = u := by
    rw [hat,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hv : dot (vec (block w)) (hat u) = 0 := by rw [hat,dot_smul_right,ho,mul_zero]
  have htest (v : Fin n → ℝ) (h₁ : dot (vec (block w)) v = 0) (h₂ : dot v v = 1)
      (ha : Safe 0.70 (vec (block w)) (hat u) v) :
      F (vec (block w)) + 0.70 * support (vec (block w)) (hat u) v ≤
        √((mass (block w) + 0.70^2) * (2/π)) := by
    have ht := switch_test hp hd le_rfl (by rwa [he]) ha h₁ h₂
    rw [he] at ht
    exact ht.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ mass (block w) + 0.70^2 from by have := h.pos; positivity)))
  refine ⟨hat u,⟨hv,hat_self hn,?_,?_⟩,?_⟩
  · intro x hx hzero
    apply hs x
    rw [lin_add,hx,zero_add,← he,lin_smul,hzero,mul_zero]
  · intro v h₁ h₂ ha
    have hh := (mul_le_mul_of_nonneg_left (htest v h₁ h₂ ha)
      (norm_pos h.pos).le).trans_lt (h.threshold v h₁ h₂)
    unfold support at hh
    unfold drift at hh
    unfold tied ties
    linarith only [hh]
  · by_contra! hh
    have ht := htest (hat u) hv (hat_self hn) (safe_self ..)
    rw [support_self] at ht
    exact (mix_threshold_row hw hc).not_ge ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mix_support hw hc hv (hat_self hn) hh) (by norm_num))).trans ht)

def inverseCheck (g : Groups) (c : Mix) (p : LightPlan) (a b : ShiftSpec) : Bool :=
  decide (0 ≤ c.Y ∧ 0 ≤ p.z ∧
    314159265359 * energy g * ((count g:ℤ)*p.t)^2 ≤
      2*10^11*((p.z+1)*2^size g)^2 ∧
    9412*(p.z+1)*c.Y*1000000 ≤
      (11350*p.z*1000000 - (10000*a.J+1350*b.J)*p.t)*c.T)

private lemma inverse_upper {d z t b c : ℝ} (hd : 0 < d) (hz : 0 ≤ z) (ht : 0 < t) (hb : 0 < b)
    (hc : 314159265359*d*(c*t)^2 ≤ 2*10^11*((z+1)*b)^2) :
    √(π*d/2)*(c/b) ≤ (z+1)/t := by
  have hπ : 10^11 * π ≤ (314159265359:ℝ) := by linarith [pi_lt_d20]
  have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ hd.le)
    (sq_nonneg (c*t))).trans hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  field_simp
  linarith only [hh]

theorem mixed_inverse {a b : ShiftSpec} {v : Fin n → ℝ}
    (hw : Matches w g) (hc : Mix.check g c = true) (hl : lightGuard g p = true)
    (hi : inverseCheck g c p a b = true)
    (h : absMean (block w) v < (c.Y:ℝ)/c.T)
    (hj : shifted (block w) v 1.25 ≤ micro a.J) (hk : shifted (block w) v 3.6 ≤ micro b.J) :
    False := by
  have hp := light_valid hw hl
  obtain ⟨he,hd,_,ht,_⟩ := of_decide_eq_true hl
  have hT := (of_decide_eq_true hc).2.2.2.1
  obtain ⟨hy,hz,hup,hcmp⟩ := of_decide_eq_true hi
  have hu : normFactor (block w) * prob (block w) ≤ ((p.z:ℝ)+1)/p.t := by
    rw [normFactor,hw.energy_eq,hw.prob_eq he]
    exact inverse_upper (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hup)
  have hh := mul_lt_mul_of_pos_left h (mul_pos (norm_pos hp.pos) hp.nonzero)
  rw [absMean,cond,mul_assoc, mul_div_cancel₀ _ hp.nonzero.ne'] at hh
  have hh' := hh.trans_le (mul_le_mul_of_nonneg_right hu (by positivity))
  have he' := tied_mono (k := block w) fun x _ => minorant (lin v x)
  rw [tied_add,tied_sub,tied_mul,tied_sub,tied_mul] at he'
  change normFactor (block w) * prob (block w) - shifted (block w) v 1.25 +
    0.135 * (normFactor (block w) * prob (block w) - shifted (block w) v 3.6) ≤
      0.9412 * tied (block w) (fun x => |lin v x|) at he'
  have hi' : 0.9412 * (((p.z:ℝ)+1)/p.t * ((c.Y:ℝ)/c.T)) ≤
      1.135*(p.z/(p.t:ℝ))-micro a.J-0.135*micro b.J := by
    have hcmp' : 9412*((p.z:ℝ)+1)*c.Y*1000000 ≤
      (11350*(p.z:ℝ)*1000000 - (10000*(a.J:ℝ)+1350*b.J)*p.t)*c.T := by exact_mod_cast hcmp
    unfold micro
    field_simp
    linarith only [hcmp']
  unfold tied at he'
  linarith only [hp.mass_lower,hi',he',hh',hj,hk]

end Halfspace.Two.Test
