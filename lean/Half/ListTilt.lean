import Half.ListMomentMerge
import Half.ListInverse

/-! # Separate tilt bounds according to the labels of the pair -/
namespace Halfspace.Two.Test
open Real Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {b v : Fin n → ℝ}
  {p : LightPlan} {d e : ℤ}

structure TiltCert where
  L : ℤ
  C : ℤ
  cert : MomentCert

def TiltCert.scalar (d e : ℤ) (c : TiltCert) : Scalar := ⟨d,e,0,0,c.L,c.C⟩

def tiltCheck (g : Groups) (p : LightPlan) (d e : ℤ) (x y z : ℕ) (c : TiltCert) : Bool :=
  let a := c.cert
  let H := 2*((x:ℤ)^2+(y:ℤ)^2)-(z:ℤ)^2
  let D := energy g
  changeCheck g a.groups x y z && a.check &&
    scalarGuard p (c.scalar d e) &&
    decide (25 ≤ D ∧ 11*p.t ≤ 10*c.L ∧ 0 < a.scale ∧
      c.L^2*D ≤ p.t^2*(2*D-H) ∧
      2*10^14*(2*c.C*a.scale*2^size a.groups)^2 ≤
        314159265358979*D*((count a.groups:ℤ)*a.target*p.t)^2)

private lemma tilt_length {k : Fin n → ℤ} {L : ℝ} (hb : IsPair b) (hd : 25 ≤ mass k)
    (hl : 1.1 ≤ L) (hc : L^2 * mass k ≤ 2 * mass k - dot (vec k) b ^ 2) :
    L ≤ length k b ∧ 0.70 * (1 + |dot (vec k) b| / mass k) ≤ leftEnd * length k b := by
  have hd' : 0 < mass k := by linarith
  have hn : L ≤ length k b := by
    apply le_of_sq_le_sq _ (show 0 ≤ length k b from sqrt_nonneg _)
    rw [pair_length hd' hb, le_sub_comm,div_le_iff₀ hd']
    linarith only [hc]
  have hu : |dot (vec k) b| / mass k ≤ 0.20 := by
    rw [div_le_iff₀ hd']
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    have hl' : 1 ≤ L^2 := by nlinarith
    nlinarith only [hc,mul_le_mul_of_nonneg_right hl' hd'.le,hd]
  have he : 0.78 ≤ leftEnd := by
    apply le_of_sq_le_sq _ left_pos.le
    rw [leftEnd,div_pow,sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hn,by linarith only [hu,mul_le_mul he (hl.trans hn) (by norm_num) left_pos.le]⟩

lemma tilt_lower {C T D Z Y A B : ℝ} (hT : 0 < T) (hD : 0 < D)
    (hZ : 0 ≤ Z) (hY : 0 ≤ Y) (hA : 0 < A) (hB : 0 < B)
    (hc : 2*10^14*(2*C*A*B)^2 ≤ 314159265358979*D*(Z*Y*T)^2) :
    C/T ≤ √(π*D/2)*(Z/B)*(Y/A)/2 := by
  have hπ : 314159265358979 ≤ 10^14 * π := by linarith [pi_gt_d20]
  have hh := hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hπ hD.le) (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,div_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp
  linarith only [hh]

set_option maxHeartbeats 600000 in
theorem tilt_elim (hw : Matches w g) (hl : lightGuard g p = true)
    (hband : Band (block w) (d/(p.t:ℝ)) (e/(p.t:ℝ)))
    (h : Low (block w) v (p.y/(p.t:ℝ))) (hb : IsPair b) (hv : 1.115 < dot v b)
    (a : PairData b) (ho : w a.j ≤ w a.i) {c : TiltCert}
    (hc : tiltCheck g p d e (w a.i) (w a.j) (a.combined w) c = true) : False := by
  simp only [tiltCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hch,hm⟩,hs⟩,hbound⟩ := hc
  obtain ⟨hd,hL,hA,hq,hC⟩ := of_decide_eq_true hbound
  have hy := of_decide_eq_true (Bool.and_eq_true_iff.mp hm).1
  have ht := (of_decide_eq_true hl).2.2.2.1
  have hp := light_valid hw hl
  have hD : 25 ≤ mass (block w) := by rw [hw.energy_eq]; exact_mod_cast hd
  have hL' : 1.1 ≤ c.L/(p.t:ℝ) := by
    have hL' : 11*(p.t:ℝ) ≤ 10*c.L := by exact_mod_cast hL
    rw [le_div_iff₀ (by positivity)]
    linarith only [hL']
  have hlen := tilt_length hb hD hL' (by
    rw [a.combined_sq ho,hw.energy_eq,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),
      mul_comm _ ((p.t:ℝ)^2)]
    exact_mod_cast hq)
  have hN : 0 < length (block w) b := lt_of_lt_of_le (by linarith only [hL']) hlen.1
  obtain ⟨hz,he,hc'⟩ := moment_cancel hw a ho hch hm
  obtain ⟨u,β,hT⟩ := h.decompose hp.pos hb hN (a.joint hz)
  have hcancel : c.C/(p.t:ℝ) ≤ cancellation (block w) (direction (block w) b) u := by
    refine le_trans ?_ (hc' u hT.u_perp hT.u_unit hT.orth hN)
    rw [he,normFactor,hw.energy_eq]
    exact tilt_lower (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by exact_mod_cast hC)
  have hr : leftEnd ≤ dot v (direction (block w) b) := by
    rw [direction,dot_comm,hat_dot,dot_comm (project (block w) b) v,project_dot h.perp]
    change _ ≤ (length (block w) b)⁻¹ * dot v b
    rw [← div_eq_inv_mul]
    unfold leftEnd
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.115) hN
      (length_bound hp.pos hb)).trans (div_le_div_of_nonneg_right hv.le hN.le)
  have hR : rightEnd ≤ 1 := by norm_num [rightEnd]
  have hc := scalar_valid hs
  exact hT.exclude h hband hcancel hc.cancel
    left_pos.le (sine_circle left_pos.le (ends.trans hR))
    (sine_circle (left_pos.le.trans ends) hR) (sqrt_nonneg _) hr ends hlen.1
    (direction_limited hp.pos hN hb (block_gap (hw.total.trans (of_decide_eq_true hl).1)) hlen.2)
      hc.left_pos hc.right_pos hc.left hc.right

end Halfspace.Two.Test
