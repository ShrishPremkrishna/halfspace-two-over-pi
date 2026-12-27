import Half.MixedSupport

/-! # Drop a direction which vanishes on every tie

The worst loss on switched levels depends only on the largest squared
ratio of the normalized null direction to the block. -/
namespace Halfspace.Two
open Real
noncomputable section
variable {n : ℕ} {H N : Fin n → ℝ} {ρ t : ℝ}

private lemma null_cs {d x z y : ℝ} (hd : 0 < d) (hd' : d ≤ 0.7)
    (ht : 0 ≤ t) (hr : 0 < ρ) (hg : 0.49*(1+t^2*ρ) ≤ t^2)
    (hx : x^2+y = 1) (hz : z^2 ≤ ρ*y) :
    d*x ≤ (1+d*z)*t := by
  have hw : (x-t*z)^2 ≤ 1+t^2*ρ := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [sq_nonneg (ρ*t*x+z),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+t^2*ρ by positivity),
      congrArg (fun u => ρ*(1+t^2*ρ)*u) hx]
  have hs : d*(x-t*z) ≤ t := by
    apply le_of_sq_le_sq _ ht
    rw [mul_pow]
    exact (mul_le_mul (by nlinarith : d^2 ≤ 0.49) hw (sq_nonneg _) (by norm_num)).trans hg
  linarith only [hs]

/-- The slope hypothesis only tests directions perpendicular to N. -/
theorem null_switch (hn : 0 < dot N N) (ho : dot H N = 0)
    (hz : ∃ x, lin H x = 0)
    (hr : 0 < ρ) (ht : 0 ≤ t) (hg : 0.49*(1+t^2*ρ) ≤ t^2)
    (hN : ∀ x, lin N x ^ 2 ≤ ρ * dot N N * lin H x ^ 2)
    {Y : ℝ} (hy : ∀ v, dot v v = 1 → dot H v = 0 → dot N v = 0 → Y ≤ G.slope H v)
    (hs : √((dot H H+t^2)*(2/π)) < F H+t*Y)
    (a : Fin n → ℝ) (δ : ℝ) (ha : dot a a = 1) (hp : dot H a = 0)
    (hd : 0 < δ) (hd' : δ ≤ 0.7) (hf : Strict (H+δ • a)) :
    2/π < W (H+δ • a) := by
  let c := dot N a / dot N N
  let w := a - c • N
  have hc : c * dot N N = dot N a := div_mul_cancel₀ _ hn.ne'
  have hw : dot N w = 0 := by unfold w; rw [dot_sub_right,dot_smul_right,hc,sub_self]
  have hw' : dot H w = 0 := by unfold w; rw [dot_sub_right,dot_smul_right,ho,hp,mul_zero,sub_zero]
  have hsum : dot w w+c^2*dot N N = 1 := by
    unfold w
    rw [dot_sub_self,dot_smul_right,dot_comm a N,dot_smul_left,dot_smul_right,← hc,ha]
    ring
  have hzero (x : Cube n) (h : lin H x = 0) : lin N x = 0 := by
    have h' := hN x
    rw [h] at h'
    nlinarith
  have hpos : 0 < dot w w := by
    apply (dot_self_nonneg _).lt_of_ne
    intro h
    have he := (dot_self_eq_zero _).mp h.symm
    obtain ⟨x,hx⟩ := hz
    apply hf x
    have hax : a = c • N := sub_eq_zero.mp he
    rw [lin_add,lin_smul,hx,hax,lin_smul,hzero x hx]; ring
  let b := √(dot w w)
  let v := b⁻¹ • w
  have hb : 0 < b := sqrt_pos.mpr hpos
  have hb' : b^2 = dot w w := sq_sqrt hpos.le
  have hv : dot v v = 1 := by
    unfold v
    rw [dot_smul_left,dot_smul_right,← hb']; field_simp
  have hv' : dot H v = 0 := by unfold v; rw [dot_smul_right,hw',mul_zero]
  have hv'' : dot N v = 0 := by unfold v; rw [dot_smul_right,hw,mul_zero]
  have hsw (x : Cube n) : ∃ α : ℝ, lin (H+δ • a) x = α*lin H x + δ*b*lin v x ∧
      1*(δ*b) ≤ α*t := by
    let z := c*lin N x / lin H x
    have he : z*lin H x = c*lin N x := by
      by_cases h : lin H x = 0
      · rw [h,hzero x h,mul_zero,mul_zero]
      exact div_mul_cancel₀ _ h
    have hratio : z^2 ≤ ρ*(c^2*dot N N) := by
      by_cases h : lin H x = 0
      · unfold z; rw [h,div_zero,zero_pow (by decide)]; positivity
      unfold z
      rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero h)]
      linarith only [mul_le_mul_of_nonneg_left (hN x) (sq_nonneg c)]
    refine ⟨1+δ*z,?_,?_⟩
    · have hlin : b*lin v x = lin a x - c*lin N x := by
        unfold v w
        rw [lin_smul,lin_sub,lin_smul,mul_inv_cancel_left₀ hb.ne']
      rw [lin_add,lin_smul]
      linarith only [congrArg (δ * ·) he, congrArg (δ * ·) hlin]
    rw [one_mul]
    exact null_cs hd hd' ht hr hg (by rw [hb',hsum]) hratio
  have h := G.switch_test hf hv hv' (mul_pos hd hb) ht hsw
  rw [one_pow,one_mul,one_mul] at h
  by_contra! hbad
  exact hs.not_ge ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy v hv hv' hv'') ht)).trans
    (h.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbad
      (add_nonneg (dot_self_nonneg _) (sq_nonneg _))))))

end
end Halfspace.Two
