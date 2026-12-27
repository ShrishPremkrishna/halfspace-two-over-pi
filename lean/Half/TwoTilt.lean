import Half.MatrixTest
import Half.CommonSlices
import Half.MixedTilt

/-! # Two twos: truncate the group energy and tilt beyond the cap -/
namespace Halfspace.Two.Pair
open Real Finset G Y Halfspace.Two.Count
noncomputable section
variable {m q : ℕ} {a D Z r cap : ℝ}

lemma slope_groups {h : ℕ} (hh : 0 < h) (hm : 0 < m) (a : Fin (h+m+q) → ℝ) (hn : dot a a = 1)
    (ho : dot (mixed h m q) a = 0) :
    let v := front h (front (h+m) a)
    let u := back h (front (h+m) a)
    let b := back (h+m) a
    Groups v u b ∧ slope (mixed h m q) a =
      (offMean h m - 2*h*twoMean h m/(4*(h:ℝ)+m)) * δ v u + tieAbs v u b := by
  intro v u b
  have g : Groups v u b := by
    rw [dot_split, dot_split (k := h)] at hn
    rw [dot_mixed] at ho
    exact ⟨hn, ho⟩
  refine ⟨g,?_⟩
  rw [← slope_formula hh hm g, tieAbs]
  rw [G.slope, triple_mean (h := h) (k := m), triple_mean (h := h) (k := m) (q := q)
    (fun x => |lin a x| * (if lin (mixed h m q) x = 0 then 1 else 0))]
  simp only [lin_mixed, lin_triple a, Ex_mul_left, Ex_mul_right, Ex_add, mean_lin, Ex_const, add_zero]
  refine congrArg₂ (· + ·) rfl (Ex_congr fun x => Ex_congr fun y => ?_)
  split_ifs <;> simp [shifted, v, u, b]

lemma contrast_energy {h : ℕ} (hh : 0 < h) (hm : 0 < m) {s : ℝ} (hs : s^2*h*m = 4*h+m)
    (V : Fin (h+m+q) → ℝ) :
    dot V (Tilt.contrast h m q s) ^ 2 =
      δ (front h (front (h+m) V)) (back h (front (h+m) V)) ^ 2*(h*m/(4*h+m:ℝ)) := by
  rw [dot_comm,Tilt.contrast_dot,sum_mu hh,sum_mu hm,δ]
  generalize μ (front h (front (h+m) V)) = x
  generalize μ (back h (front (h+m) V)) = y
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hd : (4*(h:ℝ)+m) ≠ 0 := by positivity
  have he : s*m/(4*h+m:ℝ)*(h*x)+-s*2*h/(4*h+m:ℝ)*(m*y) = s*(h*m/(4*h+m:ℝ))*(x-2*y) := by
    field_simp
    ring
  rw [he,mul_pow,mul_pow]
  have hk : s^2*(h*m/(4*h+m:ℝ))^2 = h*m/(4*h+m:ℝ) := by
    rw [div_pow,mul_div_assoc',div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((h:ℝ)*m*(4*h+m))*hs
  rw [hk]; ring

lemma pn_two : pn 2 = 1/2 := by norm_num [pn,Nat.choose]

lemma balanced (hm : 2 ≤ m) (he : Even m) :
    pn 2*pn m = tieMass 2 m*(1-t₁ 2 m/4) := by
  have hr := recurrence 0 (show 0 < m by omega)
  norm_num at hr
  rw [tie_zero he] at hr
  have hp : 0 < tieMass 2 m := tie_pos hm he
  rw [pn_two,t₁,Count.ratio]
  norm_num
  field_simp
  linarith only [hr]

lemma total_two (x : Cube 2) : total x = 0 ∨ total x = 2 ∨ total x = -2 := by
  simp only [total,lin,Fin.sum_univ_two,one_mul]
  cases x 0 <;> cases x 1 <;> norm_num [sg]

lemma first (hm : 2 ≤ m) (he : Even m) : tieFirst 2 m = tieMass 2 m*(t₁ 2 m/2) := by
  have ht := norm₂ (h := 2) (by norm_num) hm he
  rw [← mul_div_assoc,← ht,moment,tieFirst,block_formula,mean,← Ex_div]
  apply Ex_congr; intro x
  rw [← Ex_div]
  apply Ex_congr; intro y
  unfold Count.lift zeroAt value
  split_ifs
  · rcases total_two x with h | h | h <;> rw [h] <;> norm_num
  · norm_num

lemma common (hm : 2 ≤ m) (he : Even m) :
    Tilt.CommonBound 2 m (pn 2*pn m*(2/3)) := by
  intro q v u b hv hu hn
  have hs : 1*√(dot v v) ≤ E (fun x y => |form v (0 : Fin 0 → ℝ) x y|) := by
    rw [Lights.two_shift,shifted]
    simp only [lin_zero,add_zero,Ex_const,one_mul]
    apply sqrt_le_iff.mpr ⟨abs_nonneg _,?_⟩
    rw [Fin.sum_univ_two] at hv
    rw [sq_abs,dot_self_eq,Fin.sum_univ_two,show v 1 = -v 0 by linarith]
    linarith only [sq_nonneg (v 0)]
  have ht := Tilt.common_bound (by omega) he (by decide) v u b hu hn hs
  rwa [one_mul,sub_add_cancel,mul_one] at ht

lemma root_two : √2 ≤ 1.41422 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

/-- The scalar comparisons for two twos and m ones. -/
theorem win (hm : 6 ≤ m) (he : Even m) (s : Sample.Check 2 m a D Z (169/400)) (hr : r ≤ 0.7)
    (h1 : Z ≤ 8+m+4*Count.ratio 2 m+0.65*(t₁ 2 m*(m+8)/(4*(m+4))-D)+
      0.4714*0.7599*(1-t₁ 2 m/4))
    (h2 : Z ≤ 8+m+4*Count.ratio 2 m+0.85*(t₁ 2 m*(m+8)/(4*(m+4))-D)+
      0.4714*0.5267*(1-t₁ 2 m/4))
    (safe : (r*(1+4/(8+m)))^2 ≤ 0.85^2*(2*m/(8+m))) : MixedAt 2 m r := by
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let g := √((8+(m:ℝ))/(2*m))
  have hg : 0 < g := by unfold g; positivity
  have hg2 : g^2 = (8+(m:ℝ))/(2*m) := sq_sqrt (by positivity)
  have hg' : g^2*(2:ℕ)*m = 4*(2:ℕ)+m := by rw [hg2]; push_cast; field_simp; norm_num
  have hp : 0 < tieMass 2 m := tie_pos hm2 he
  have hx : 0 ≤ Count.ratio 2 m := by
    have ht := balanced hm2 he
    have h0 : 0 ≤ tieFirst 2 m := by
      rw [tieFirst,block_formula]
      exact Ex_nonneg fun x => Ex_nonneg fun y => by split <;> positivity
    rw [first hm2 he] at h0
    have h1 := nonneg_of_mul_nonneg_right h0 hp
    rw [t₁] at h1
    push_cast at h1
    have h2 : 0 ≤ (2*(m:ℝ)/2/2)*Count.ratio 2 m := by linarith only [h1]
    exact nonneg_of_mul_nonneg_right h2 (by positivity)
  set p := tieMass 2 m with hpd
  set x := Count.ratio 2 m with hxd
  set t := t₁ 2 m with htd
  have htn : 0 ≤ t := by rw [htd,t₁]; positivity
  have hbal := balanced hm2 he
  have hq : 0 ≤ 1-t/4 := by
    have := mul_pos (pn_pos 2) (pn_pos m)
    rw [hbal] at this
    exact (pos_of_mul_pos_right this hp.le).le
  have w0 : 0 < √2 := by positivity
  have w2 : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  let A := g*(tieFirst 2 m - |offMean 2 m-2*(2:ℕ)*twoMean 2 m/(4*(2:ℕ)+m : ℝ)|)
  let B := pn 2*pn m*(2/3)
  let Y := √2*(p*Z-twoMean 2 m)
  have hY : Y = √2*p*(Z-(8+m+4*x)) := by
    unfold Y
    rw [mean_eq (by norm_num) hm2 he]
    push_cast; ring
  have hD := s.nonneg
  have hA : √2*p*(t*(m+8)/(4*(m+4))-D) ≤ A := by
    have ed := drift_eq (h := 2) (by norm_num) hm2 he
    have e1 : A = p*(g*t/2-g*(x*(2*m/(8+m)))) := by
      unfold A
      rw [first hm2 he,ed,abs_of_nonneg (by positivity)]
      push_cast; ring
    have e2 : √2*((m+8)/(2*(m+4))) ≤ g := by
      apply le_sqrt_of_sq_le
      rw [mul_pow,sq_sqrt (by norm_num),div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hm0]
    have e3 : g*(x*(2*m/(8+m))) ≤ √2*D := by
      apply le_of_sq_le_sq _ (by positivity)
      have hs := s.drift
      push_cast at hs
      have hk : (g*(x*(2*m/(8+m))))^2 = x^2*(2*m/(4*2+m)) := by
        rw [mul_pow,hg2,mul_pow]; field_simp; ring
      rw [hk,mul_pow,sq_sqrt (by norm_num)]
      exact hs
    rw [e1,mul_comm (√2) p,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have e4 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ t/2 by positivity)
    have e5 : √2*(t*(m+8)/(4*(m+4))) = √2*((m+8)/(2*(m+4)))*(t/2) := by field_simp; norm_num
    rw [mul_sub,e5]
    linarith only [e3,e4]
  have hB : √2*p*(0.4714*(1-t/4)) ≤ B := by
    unfold B
    rw [hbal]
    have := mul_le_mul_of_nonneg_right root_two (mul_nonneg hp.le hq)
    linarith only [this,mul_nonneg hp.le hq]
  have hB0 : 0 ≤ B := by unfold B; have := pn_pos 2; have := pn_pos m; positivity
  have hup : 0 ≤ √2*p := by positivity
  have hl : (0.7599:ℝ) ≤ √(1-0.65^2) := le_sqrt_of_sq_le (by norm_num)
  intro q₀
  refine Tilt.mixed_tilt (by norm_num) (by decide) he hg hg' (μ := 1/√2) (Y := Y) (A := A)
    (B := B) (l := 0.65) (b := √(1-0.65^2)) (Sample.length_le hr) s.trial_length ?_ le_rfl
    (common hm2 he) hB0 ?_ ?_ ?_ ?_
  · intro X y hv
    have hX : |total X| ≤ 2 := by
      rcases total_two X with h | h | h <;> rw [h] <;> norm_num
    have hw : 2 ≤ |value X y| := by
      obtain ⟨k,hk⟩ := lattice he X y
      change value X y = 2*(k:ℝ) at hk
      rw [hk] at hv ⊢
      have hk0 : k ≠ 0 := by rintro rfl; simp at hv
      have : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [abs_mul,abs_two]; linarith
    have hc : |total X-2*(2:ℕ)/(4*(2:ℕ)+m:ℝ)*value X y| ≤ (1+4/(8+m))*|value X y| := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*(2:ℕ)/(4*(2:ℕ)+m:ℝ))]
      have : (2*(2:ℕ)/(4*(2:ℕ)+m:ℝ)) = 4/(8+m) := by push_cast; norm_num
      rw [this]
      linarith only [hX,hw]
    have hs : r*(1+4/(8+m))*g ≤ 0.85 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow,hg2]
      have := mul_le_mul_of_nonneg_right safe (show 0 ≤ (8+(m:ℝ))/(2*m) by positivity)
      apply this.trans (le_of_eq _)
      field_simp
    rcases le_or_gt 0 r with h0 | h0
    · calc r*(g*|total X-2*(2:ℕ)/(4*(2:ℕ)+m:ℝ)*value X y|)
            ≤ r*(g*((1+4/(8+m))*|value X y|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hg.le) h0
        _ = r*(1+4/(8+m))*g*|value X y| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h0.le (by positivity)).trans (by positivity)
  · rw [sq_sqrt (by norm_num)]; norm_num
  · rw [hY]
    have k1 := mul_le_mul_of_nonneg_left h1 hup
    have k2 := mul_le_mul_of_nonneg_right hl hB0
    linarith only [k1,k2,hA,hB]
  · rw [hY]
    have k1 := mul_le_mul_of_nonneg_left h2 hup
    linarith only [k1,hA,hB]
  · intro q V σ hσ hn ho h0 hlt
    have hs : σ^2*(2:ℕ)*m = 4*(2:ℕ)+m := by rw [← sq_abs,hσ,hg']
    obtain ⟨hgr,hsl⟩ := slope_groups (by norm_num) (by omega) V hn ho
    rw [hsl]
    apply s.bound le_rfl hm2 he _ _ _ hgr
    rw [← contrast_energy (by norm_num) (by omega) hs]
    nlinarith only [h0,hlt]

end
end Halfspace.Two.Pair
