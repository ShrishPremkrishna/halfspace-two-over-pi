import Half.TestCovariance
import Half.TestMassBound
import Half.TestScalar

/-! # Assembling the light test

Two ordinary table references (one for the original block, one for
cancellation) and one inverse table reference suffice. The two ordinary
entries need not be the same. All inverse arcs use the same pair cap.
-/
namespace Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b : Fin n → ℝ} {s : ShiftSpec} {L : ℝ}

lemma pair_int (hb : IsPair b) : ∃ m : Fin n → ℤ, vec m = b := by
  obtain ⟨a⟩ := pair_data hb
  refine ⟨fun l => (if l = a.i then a.s else 0) + (if l = a.j then a.t else 0),?_⟩
  funext l
  rw [congrFun a.eq l]
  simp [vec]

lemma Fits.pair_dot (h : Fits k s) (hd : 0 < mass k) (hb : IsPair b) :
    |dot (vec k) b| ≤ micro s.H * √(mass k) := by
  obtain ⟨m,hm⟩ := pair_int hb
  have he : mass m = 2 := by rw [mass,hm,hb.dot_self]
  have hh := h.pair.project m he.ge
  rw [he,hm,unitBlock,hat_dot,abs_mul,abs_inv,abs_of_nonneg (sqrt_nonneg _)] at hh
  change (√(mass k))⁻¹ * _ ≤ _ at hh
  rw [inv_mul_le_iff₀ (sqrt_pos.mpr hd)] at hh
  linarith only [hh]

lemma Fits.length_safe (h : Fits k s) (hd : 162 ≤ mass k) (hb : IsPair b)
    (hL : 1 ≤ L) (hH : L^2 + (micro s.H)^2 ≤ 2) :
    L ≤ length k b ∧ 0.70 * (1 + |dot (vec k) b| / mass k) ≤ leftEnd * length k b := by
  have hd' : 0 < mass k := by linarith
  have hh := h.pair_dot hd' hb
  have hn : L ≤ length k b := by
    apply le_of_sq_le_sq _ (show 0 ≤ length k b from sqrt_nonneg _)
    rw [pair_length hd' hb,le_sub_comm,div_le_iff₀ hd']
    have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow,sq_sqrt hd'.le] at he
    linarith only [he,mul_le_mul_of_nonneg_right hH hd'.le]
  have hu : |dot (vec k) b| / mass k ≤ 0.1 := by
    rw [div_le_iff₀ hd']
    have hm : micro s.H ≤ 1 := by nlinarith
    refine hh.trans ((mul_le_of_le_one_left (sqrt_nonneg _) hm).trans ?_)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hd'.le]
    nlinarith only [hd]
  refine ⟨hn,le_trans ?_ (le_mul_of_one_le_right left_pos.le (hL.trans hn))⟩
  have he : 0.78 ≤ leftEnd := by
    apply le_of_sq_le_sq _ left_pos.le
    rw [leftEnd,div_pow,sq_sqrt (by norm_num)]
    norm_num
  linarith only [he,hu]

structure LightRow (k : Fin n → ℤ) (p : LightPlan) (a : Scalar)
    (f g : ShiftSpec) (s R : ℝ) : Prop where
  geometry : LightGeometry k s R
  delta : 1-p.z/(p.t:ℝ)+7*s*R+allowance s ≤ a.delta/(p.t:ℝ)
  eta : s+5.5*s^2+allowance s ≤ a.eta/(p.t:ℝ)
  len : 1 ≤ a.length/(p.t:ℝ)
  pair : (a.length/(p.t:ℝ))^2 + (micro f.H)^2 ≤ 2
  ordinary : TableEntry f
  inverse : TableEntry g
  fit₁ : Fits k f
  fit₂ : Fits k g
  uncapped : f.cap = false
  freq₁ : micro f.z = 1.25
  freq₂ : micro g.z = 3.6
  j : micro f.J ≤ a.ordinary/(p.t:ℝ)
  l : micro g.J ≤ a.inverse/(p.t:ℝ)
  merged : ∀ b, ∀ q : PairData b, CancelTest k (q.merge k) (a.cancel/(p.t:ℝ))

theorem light_row {G : Groups} {p : LightPlan} {a : Scalar} {f g : ShiftSpec} {s R : ℝ}
    (hw : Matches (fun i => (k i).natAbs) G)
    (hc : lightGuard G p = true) (hs : scalarGuard p a = true)
    (h : LightRow (block fun i => (k i).natAbs) p a f g s R) : Stable k 0.70 := by
  have hl := light_valid hw hc
  have he := even_block (hw.total.trans (of_decide_eq_true hc).1)
  have ha := scalar_valid hs
  have hd := h.geometry.large
  refine light_checked hw hc ha ⟨light_band h.geometry he hl.mass_lower h.delta h.eta,
    ?_,?_,fun b hb => (h.fit₁.length_safe hd hb h.len h.pair).1,
    fun b hb => (h.fit₁.length_safe hd hb h.len h.pair).2,?_,?_⟩
  · intro v ho hv
    rw [← h.freq₁]
    exact (h.fit₁.shift h.ordinary he hl.pos v ho hv (by simp [h.uncapped])).trans h.j
  · intro v ho hv hn _
    rw [← h.freq₂]
    exact (h.fit₂.shift h.inverse he hl.pos v ho hv (fun _ => hn)).trans h.l
  · intro b hb
    obtain ⟨q⟩ := pair_data hb
    exact q.joint (h.merged b q).pos
  · intro b hb u ho hu he'
    obtain ⟨q⟩ := pair_data hb
    exact (h.merged b q).bound hl.pos ha.cancel q
      (ha.length.trans_le (h.fit₁.length_safe hd hb h.len h.pair).1) ho hu he'

end
end Halfspace.Two.Test
