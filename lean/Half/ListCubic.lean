import Half.ListAuxCheck

/-! # Individually chosen cubic coefficients

Only symmetry and the zero identities are needed. A sparse table
indexed by elementary symmetric polynomials supplies the coefficients.
The kernel checks the resulting integer margins in full. -/
namespace Halfspace.Two.Test

abbrev Coefficients := List (ℕ × ℤ)

def coefficient (key : ℕ) : Coefficients → ℤ
  | [] => 0
  | (k,v)::rest => if k = key then v else coefficient key rest

def symmetryKey (a b c : ℕ) :=
  10000*(a+b+c) + 100*(a*b + b*c + c*a) + a*b*c

structure CubicData where
  u : Coefficients
  v : Coefficients
  s : Coefficients

def CubicData.build (d : CubicData) (g : Groups) (p : Plan) : Cubic where
  U a b c := if a*b*c = 0 then 0
    else coefficient (symmetryKey a b c) d.u * p.scale^3 * count g
  V a b := if b = 0 then 0 else coefficient (10*a+b) d.v * p.scale^3 * count g
  S a := if a = 0 then 0 else coefficient a d.s * p.scale^3 * count g
  swap a b c := by
    rw [show symmetryKey a b c = symmetryKey b a c by unfold symmetryKey; ring, mul_comm a b]
  swap' a b c := by
    rw [show symmetryKey a b c = symmetryKey a c b by unfold symmetryKey; ring,
      show a*b*c = a*c*b by ring]
  U0 a b := by simp
  V0 a := by simp
  S0 := by simp

def customCheck (g : Groups) (p : MixCert) (d : CubicData) : Bool :=
  p.mix.check g && momentCheck g p.plan (d.build g p.plan) (prices p.weights)

theorem checked_custom {n : ℕ} {k : Fin n → ℤ} {g : Groups} {p : MixCert} {d : CubicData}
    (hw : Matches (fun i => (k i).natAbs) g) (hc : customCheck g p d = true) :
    Stable k 0.70 := by
  obtain ⟨hm,hq⟩ := Bool.and_eq_true_iff.mp hc
  have hv := valid hw (Bool.and_eq_true_iff.mp hq).1
  apply reflect_stable
  apply radial hv.mass_pos (by norm_num) le_rfl
    (fun hs => (hv.prob_pos.ne' (prob_zero hs)).elim) (mix_threshold_row hw hm)
  intro v ho hu
  apply mix_support hw hm ho hu
  have h := checked_moment hw hq ho hu
  simpa only [MixCert.plan,Plan.y,Plan.u,Int.cast_zero,zero_div,add_zero] using h.le

end Halfspace.Two.Test
