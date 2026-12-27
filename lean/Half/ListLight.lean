import Half.ListBand
import Half.ListFit

/-! # The two-frequency test with finite covariance certificates -/
namespace Halfspace.Two.Test.Finite
open Real
variable {n : ℕ} {k : Fin n → ℤ} {s : ShiftSpec} {b : Fin n → ℝ} {L : ℝ}

private lemma short_length (h : Fits k s) (hd : 20 ≤ mass k) (hb : IsPair b)
    (hL : 1.15 ≤ L) (hH : L^2 + (micro s.H)^2 ≤ 2) :
    L ≤ length k b ∧ 0.70 * (1 + |dot (vec k) b| / mass k) ≤ leftEnd * length k b := by
  have hd' : 0 < mass k := by linarith
  have hh := h.pair_dot hd' hb
  have hn : L ≤ length k b := by
    apply le_of_sq_le_sq _ (show 0 ≤ length k b from sqrt_nonneg _)
    rw [pair_length hd' hb, le_sub_comm, div_le_iff₀ hd']
    have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow,sq_sqrt hd'.le] at he
    linarith only [he,mul_le_mul_of_nonneg_right hH hd'.le]
  have hu : |dot (vec k) b| / mass k ≤ 0.25 := by
    rw [div_le_iff₀ hd']
    have hm : micro s.H ≤ 1 := by nlinarith
    refine hh.trans ((mul_le_of_le_one_left (sqrt_nonneg _) hm).trans ?_)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hd'.le]
    nlinarith only [hd]
  have he : 0.78 ≤ leftEnd := by
    apply le_of_sq_le_sq _ left_pos.le
    rw [leftEnd,div_pow,sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hn,by linarith only [hu,mul_le_mul he (hL.trans hn) (by norm_num) left_pos.le]⟩

structure Cert where
  plan : LightPlan
  scalar : Scalar
  pair : ℤ
  many : ℤ
  merge : MergePlan

def check (G : Groups) (c : Cert) (f g s : ShiftSpec) : Bool :=
  let A := aggregate G
  lightGuard G c.plan && scalarGuard c.plan c.scalar &&
    finiteBand G c.plan c.scalar && decide (20 ≤ energy G ∧ 115*c.plan.t ≤ 100*c.scalar.length) &&
    switchGuard c.plan c.scalar f g &&
    fitGuard A f c.pair c.many && fitGuard A g c.pair c.many &&
    cancelGuard c.merge.mass s c.plan.t c.scalar.cancel && allMerges G c.merge s

theorem checked {G : Groups} {c : Cert} {f g s : ShiftSpec}
    (hw : Matches (fun i => (k i).natAbs) G) (hf : TableEntry f) (hg : TableEntry g)
    (hs : TableEntry s) (hc : check G c f g s = true) : Stable k 0.70 := by
  simp only [check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl,ha⟩,hd⟩,hx⟩,hw'⟩,h₁⟩,h₂⟩,hu⟩,hm⟩ := hc
  have he := even_block (hw.total.trans (of_decide_eq_true hl).1)
  have hr := original_rep hw
  have hfit := (fit_valid hr h₁).2
  have hfit' := (fit_valid hr h₂).2
  have hp := light_valid hw hl
  have hh := scalar_valid ha
  obtain ⟨_,hH,hcap,hf₁,hf₂,hj,hk⟩ := switch_valid hw'
  obtain ⟨hmass,hlen⟩ := of_decide_eq_true hx
  have hmass' : 20 ≤ mass (block fun i => (k i).natAbs) := by
    rw [hw.energy_eq]; exact_mod_cast hmass
  have hlen' : 1.15 ≤ c.scalar.length/(c.plan.t:ℝ) := by
    have ht := (of_decide_eq_true hw').1
    rw [le_div_iff₀ (by positivity : 0 < (c.plan.t:ℝ))]
    have h : 115*(c.plan.t:ℝ) ≤ 100*c.scalar.length := by exact_mod_cast hlen
    linarith
  refine light_checked hw hl hh ⟨finite_band hw hl hd,?_,?_,
    fun b hb => (short_length hfit hmass' hb hlen' hH).1,
    fun b hb => (short_length hfit hmass' hb hlen' hH).2,?_,?_⟩
  · intro v ho hv
    rw [← hf₁]
    exact (hfit.shift hf he hp.pos v ho hv (by simp [hcap])).trans hj
  · intro v ho hv hn _
    rw [← hf₂]
    exact (hfit'.shift hg he hp.pos v ho hv (fun _ => hn)).trans hk
  · intro b hb
    obtain ⟨q⟩ := pair_data hb
    exact q.joint (all_cancel hw he hs hu hm q).pos
  · intro b hb v ho hv he'
    obtain ⟨q⟩ := pair_data hb
    exact (all_cancel hw he hs hu hm q).bound hp.pos hh.cancel q
      (hh.length.trans_le (short_length hfit hmass' hb hlen' hH).1) ho hv he'

end Halfspace.Two.Test.Finite
