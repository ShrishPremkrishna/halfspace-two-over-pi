import Half.ListAux

/-! # Mixing an auxiliary with the absolute moment -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {k : Fin n → ℤ}

structure Mix where
  b : ℕ
  T : ℤ
  l : ℤ
  A : ℤ
  V : ℤ
  Y : ℤ

def Mix.budget (g : Groups) (c : Mix) : ℤ :=
  (count g:ℤ)*(c.T - |c.l| * freq g c.b)*c.Y - c.V*c.T

def Mix.check (g : Groups) (c : Mix) : Bool :=
  let R := 10 * first g * c.T^2 + 7*c.budget g
  decide (total g = 2*center g ∧ 0 < energy g ∧ 0 < count g ∧ 0 < c.T ∧ c.b ≠ 0 ∧
    0 ≤ c.V ∧ |c.l| * freq g c.b ≤ c.T ∧ auxError g c.b c.T c.l c.A ≤ c.V^2 ∧
    0 < R ∧ 2*10^14 * (100*energy g+49) * (2^size g*c.T^2)^2 < 314159265358979 * R^2)

private lemma mix_threshold {d m t b y : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hr : 0 < 10*m*t^2+7*y)
    (hc : 2*10^14*(100*d+49)*(b*t^2)^2 < 314159265358979*(10*m*t^2+7*y)^2) :
    √((d+0.70^2)*(2/π)) < m/b + 0.70 * (y / (b*t^2)) := by
  have he : m/b + 0.70 * (y / (b*t^2)) = (10*m*t^2+7*y)/(10*b*t^2) := by
    field_simp; ring
  rw [he]
  apply (Real.sqrt_lt' (by positivity)).mpr
  have hπ : 314159265358979 ≤ 10^14 * π := by linarith [pi_gt_d20]
  have hh := hc.trans_le (mul_le_mul_of_nonneg_right hπ (sq_nonneg _))
  field_simp
  linarith only [hh]

variable {c : Mix}

lemma mix_support (hw : Matches w g) (hc : Mix.check g c = true)
    {v : Fin n → ℝ} (ho : dot (vec (block w)) v = 0) (hu : dot v v = 1)
    (hy : (c.Y:ℝ)/c.T ≤ absMean (block w) v) :
    (c.budget g : ℝ) / (2^size g * (c.T:ℝ)^2) ≤
      drift (block w) v + ties (block w) (fun x => |lin v x|) := by
  obtain ⟨he,_,hz,ht,hb,hv,hl,herr,_⟩ := of_decide_eq_true hc
  have ht' : 0 < (c.T:ℝ) := by exact_mod_cast ht
  have hp : 0 < prob (block w) := by rw [hw.prob_eq he]; positivity
  have herr' := aux_drift hw he hb hp hz hv herr ho hu
  have hl' : |(c.l:ℝ)| * freq g c.b ≤ (c.T:ℝ) := by exact_mod_cast hl
  have ha := aux_bound (block w) v (signs_le hw hb)
  have hmul : -( |(c.l:ℝ)| * (freq g c.b * absMean (block w) v)) ≤
      (c.l:ℝ) * aux (block w) (groupSigns w c.b) v := by
    apply neg_le.mpr
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (count g))
  have hties : 2^size g * ties (block w) (fun x => |lin v x|) =
      (count g:ℝ)*absMean (block w) v := by
    rw [absMean,cond,hw.prob_eq he]
    field_simp
  have hy' := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht').mp hy)
    (mul_nonneg (Nat.cast_nonneg (count g)) (sub_nonneg.mpr hl'))
  rw [div_le_iff₀ (by positivity)]
  unfold Mix.budget
  push_cast
  linarith only [hy',mul_le_mul_of_nonneg_right herr' ht'.le,
    mul_le_mul_of_nonneg_right hm ht'.le,congrArg (fun v => v*(c.T:ℝ)^2) hties]

lemma mix_threshold_row (hw : Matches w g) (hc : Mix.check g c = true) :
    √((mass (block w)+0.70^2)*(2/π)) <
      F (vec (block w)) + 0.70 * ((c.budget g:ℝ)/(2^size g * (c.T:ℝ)^2)) := by
  obtain ⟨he,_,_,ht,_,_,_,_,hr,hs⟩ := of_decide_eq_true hc
  rw [hw.energy_eq,hw.first_eq he]
  exact mix_threshold (by positivity) (by positivity) (by exact_mod_cast hr) (by exact_mod_cast hs)

structure MixCert where
  mix : Mix
  h : ℤ
  weights : Overrides

def MixCert.plan (p : MixCert) : Plan := ⟨p.mix.T,0,p.h,p.mix.Y,0⟩

def mixCheck (g : Groups) (p : MixCert) : Bool :=
  p.mix.check g && (decide (p.mix.Y ≤ 0) ||
    momentCheck g p.plan (pilot g p.plan) (prices p.weights))

theorem checked_mix {p : MixCert} (hw : Matches (fun i => (k i).natAbs) g)
    (hc : mixCheck g p = true) : Stable k 0.70 := by
  obtain ⟨hm,hq⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨he,hd,hz,ht,_⟩ := of_decide_eq_true hm
  apply reflect_stable
  have hp : 0 < prob (block fun i => (k i).natAbs) := by rw [hw.prob_eq he]; positivity
  apply radial (by rw [hw.energy_eq]; positivity) (by norm_num) le_rfl
    (fun hs => (hp.ne' (prob_zero hs)).elim) (mix_threshold_row hw hm)
  intro v ho hv
  apply mix_support hw hm ho hv
  rcases Bool.or_eq_true_iff.mp hq with h|h
  · have hy := of_decide_eq_true h
    refine le_trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hy) (by positivity)) ?_
    exact div_nonneg (Ex_nonneg fun x => by split <;> positivity) hp.le
  have h' := checked_moment hw h ho hv
  simpa only [MixCert.plan,Plan.y,Plan.u,Int.cast_zero,zero_div,add_zero] using h'.le

end Halfspace.Two.Test
