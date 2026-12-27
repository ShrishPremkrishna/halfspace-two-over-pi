import Half.ListSharpInt

/-! # A tilt for a specified pair threshold -/
namespace Halfspace.Two.Test
open Real

structure SharpCert where
  cross : CrossPlan
  C : ℤ
  cert : MomentCert

def combinedLabel (x y : ℕ) (s : ℤ) := if s = 1 then x-y else x+y

def sharpCheck (g : Groups) (p : LightPlan) (r t : ℤ) (x y : ℕ) (s : ℤ) (c : SharpCert) : Bool :=
  let a := c.cert
  let H := ((x:ℤ)+s*y)^2
  let D := energy g
  changeCheck g a.groups x y (combinedLabel x y s) && a.check &&
    crossCheck g x y s p.t c.cross &&
    decide (36 ≤ D ∧ 115^2*D ≤ 100^2*(2*D-H) ∧ 0 < a.scale ∧
      2*10^14*(2*c.C*a.scale*2^size a.groups)^2 ≤
        314159265358979*D*((count a.groups:ℤ)*a.target*p.t)^2 ∧
      c.cross.U ≤ c.C ∧
      1000000*p.y ≤ r*c.cross.P + t*(c.C-c.cross.U) ∧
      1000000*p.y ≤ 900000*c.cross.P + 435889*(c.C-c.cross.U))

structure Arc (r t : ℤ) (cap : ℝ) : Prop where
  lower : 0.735 ≤ micro r
  upper : micro r ≤ rightEnd
  small : micro t ≤ sine (micro r)
  limit : micro r * √2 ≤ cap

private lemma sharp_end {P y U C T a b ρ : ℝ} (ht : 0 < T) (hP : 0 ≤ P) (hu : U ≤ C)
    (ha : a/1000000 ≤ ρ) (hb : b/1000000 ≤ sine ρ)
    (he : 1000000*y ≤ a*P+b*(C-U)) :
    y/T ≤ ρ*(P/T)+sine ρ*(C/T-U/T) := by
  have h := mul_le_mul_of_nonneg_right ha hP
  have h' := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu)
  field_simp
  linarith only [h,h',he]

variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {b v : Fin n → ℝ}
  {p : LightPlan} {r t : ℤ} {cap : ℝ}

set_option maxHeartbeats 800000 in
theorem sharp_elim (hw : Matches w g) (hl : lightGuard g p = true)
    (h : Low (block w) v (p.y/(p.t:ℝ))) (hb : IsPair b) (hv : cap < dot v b)
    (hr : Arc r t cap) (a : PairData b) (ho : w a.j ≤ w a.i) {c : SharpCert}
    (hc : sharpCheck g p r t (w a.i) (w a.j) a.sgnPair c = true) : False := by
  simp only [sharpCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hch,hm⟩,hx⟩,hbound⟩ := hc
  obtain ⟨hd,hL,hA,hC,hU,h₁,h₂⟩ := of_decide_eq_true hbound
  have hP := (of_decide_eq_true hx).2.1
  have hy := of_decide_eq_true (Bool.and_eq_true_iff.mp hm).1
  have ht := (of_decide_eq_true hl).2.2.2.1
  have hp := light_valid hw hl
  have hD : 36 ≤ mass (block w) := by rw [hw.energy_eq]; exact_mod_cast hd
  have hsq : 115^2 * mass (block w) ≤
      100^2 * (2 * mass (block w) - dot (vec (block w)) b ^ 2) := by
    rw [a.dot_sq_sign,hw.energy_eq]
    exact_mod_cast hL
  have hlen : 1.15 ≤ length (block w) b := by
    apply le_of_sq_le_sq _ (show 0 ≤ length (block w) b from sqrt_nonneg _)
    rw [pair_length hp.pos hb, le_sub_comm,div_le_iff₀ hp.pos]
    linarith only [hsq]
  have hN : 0 < length (block w) b := by linarith only [hlen]
  have hs : 0.70 * (1 + |dot (vec (block w)) b| / mass (block w)) ≤ micro r * length (block w) b := by
    have hq : |dot (vec (block w)) b|/mass (block w) ≤ 1/6 := by
      rw [div_le_iff₀ hp.pos]
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      nlinarith only [hD,hsq]
    linarith only [hq,mul_le_mul hr.lower hlen (by norm_num) (by linarith [hr.lower])]
  have hcomb : combinedLabel (w a.i) (w a.j) a.sgnPair = a.combined w := by
    rcases a.left with ha|ha <;> rcases a.right with hb|hb <;>
      norm_num [combinedLabel,PairData.combined,PairData.sgnPair,ha,hb]
  rw [hcomb] at hch
  obtain ⟨hz,he,hc'⟩ := moment_cancel hw a ho hch hm
  obtain ⟨u,β,hT⟩ := h.decompose hp.pos hb hN (a.joint hz)
  have hcancel : c.C/(p.t:ℝ) ≤ cancellation (block w) (direction (block w) b) u := by
    refine le_trans ?_ (hc' u hT.u_perp hT.u_unit hT.orth hN)
    rw [he,normFactor,hw.energy_eq]
    exact tilt_lower (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by exact_mod_cast hC)
  have hpos : 0 ≤ micro r := by linarith [hr.lower]
  have hle : micro r ≤ dot v (direction (block w) b) := by
    rw [direction,dot_comm,hat_dot,dot_comm (project (block w) b) v,project_dot h.perp]
    change _ ≤ (length (block w) b)⁻¹ * dot v b
    rw [← div_eq_inv_mul,le_div_iff₀ hN]
    exact (mul_le_mul_of_nonneg_left (length_bound hp.pos hb) hpos).trans (hr.limit.trans hv.le)
  have hR : rightEnd ≤ 1 := by norm_num [rightEnd]
  obtain ⟨hdiag,hcross⟩ := cross_valid hw hl a hb hx hT.u_perp hT.u_unit
    (direction_orth hN hT.u_perp hT.orth)
  have hu : (c.cross.U:ℝ) ≤ c.C := by exact_mod_cast hU
  refine hT.sharp_exclude h hdiag hcross hcancel
    (div_le_div_of_nonneg_right hu (by positivity)) hpos (sine_circle hpos (hr.upper.trans hR))
    (sine_circle (hpos.trans hr.upper) hR) (sqrt_nonneg _) hle hr.upper
    (direction_limited hp.pos hN hb (block_gap (hw.total.trans (of_decide_eq_true hl).1)) hs) ?_ ?_
  · exact sharp_end (a := r) (b := t) (by positivity) (by positivity) hu le_rfl hr.small
      (by exact_mod_cast h₁)
  · have hb' : 435889/1000000 ≤ sine rightEnd := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [rightEnd,sq_sqrt (by norm_num)]
      norm_num
    exact sharp_end (a := 900000) (by positivity) (by positivity) hu (by norm_num [rightEnd]) hb'
      (by exact_mod_cast h₂)

end Halfspace.Two.Test
