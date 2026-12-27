import Half.TestFitInt

/-! # Integer checks for the covariance band and the switch -/
namespace Halfspace.Two.Test
open Real
variable {n : ℕ} {k : Fin n → ℤ} {A : Aggregate} {p : LightPlan} {a : Scalar}

structure GeometryPlan where
  top : ℤ
  S : ℤ
  R : ℤ

def geometryGuard (A : Aggregate) (g : GeometryPlan) : Bool :=
  decide (162 ≤ secondSum A ∧ 0 ≤ g.top ∧ overSum A g.top = 0 ∧
    1000000*g.top^2 ≤ g.S*secondSum A ∧ 1000000*fourthSum A ≤ g.R*secondSum A^2 ∧
    52*secondSum A ≤ 100*onesSum A ∧ 0 ≤ g.S ∧ g.S ≤ 100000 ∧ 0 ≤ g.R)

lemma geometry_valid {g : GeometryPlan} (h : Represents A k) (hc : geometryGuard A g = true) :
    LightGeometry k (micro g.S) (micro g.R) := by
  obtain ⟨hd,hb,ho,hs,hf,hw,hp,hu,hr⟩ := of_decide_eq_true hc
  have hd' : 162 ≤ (secondSum A:ℝ) := by exact_mod_cast hd
  have hs' : 1000000*(g.top:ℝ)^2 ≤ (g.S:ℝ)*secondSum A := by exact_mod_cast hs
  have hf' : 1000000*(fourthSum A:ℝ) ≤ (g.R:ℝ)*secondSum A^2 := by exact_mod_cast hf
  have hw' : 52*(secondSum A:ℝ) ≤ 100*(onesSum A:ℝ) := by exact_mod_cast hw
  rw [h.squares] at hd' hs' hf' hw'
  rw [h.fourths] at hf'
  rw [h.ones] at hw'
  unfold micro
  refine ⟨hd',?_,by linarith only [hf'],by linarith only [hw'],by positivity,?_,by positivity⟩
  · intro i
    have he := pow_le_pow_left₀ (abs_nonneg _) (h.cap hb ho i) 2
    rw [sq_abs] at he
    linarith only [hs',he]
  linarith only [show (g.S:ℝ) ≤ 100000 by exact_mod_cast hu]

def costInt (S : ℤ) : ℤ := if S ≤ 73000 then 6000 else if S ≤ 80010 then 9000 else 39000

lemma cost_eq (S : ℤ) : allowance (micro S) = micro (costInt S) := by
  have ha : micro S ≤ 0.073 ↔ S ≤ 73000 := by
    rw [show (0.073:ℝ) = micro 73000 by norm_num [micro]]
    unfold micro
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    exact_mod_cast Iff.rfl
  have hb : micro S ≤ 0.08001 ↔ S ≤ 80010 := by
    rw [show (0.08001:ℝ) = micro 80010 by norm_num [micro]]
    unfold micro
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    exact_mod_cast Iff.rfl
  unfold allowance costInt
  simp only [ha,hb]
  split_ifs <;> norm_num [micro]

def bandGuard (g : GeometryPlan) (p : LightPlan) (a : Scalar) : Bool :=
  decide (0 < p.t ∧
    p.t*(7*g.S*g.R+1000000*costInt g.S) ≤ 1000000000000*(a.delta+p.z-p.t) ∧
    p.t*(2000000*(g.S+costInt g.S)+11*g.S^2) ≤ 2000000000000*a.eta)

lemma band_valid {g : GeometryPlan} (h : bandGuard g p a = true) :
    1-p.z/(p.t:ℝ)+7*micro g.S*micro g.R+allowance (micro g.S) ≤ a.delta/(p.t:ℝ) ∧
    micro g.S+5.5*micro g.S^2+allowance (micro g.S) ≤ a.eta/(p.t:ℝ) := by
  obtain ⟨ht,hd,he⟩ := of_decide_eq_true h
  have hd' : (p.t:ℝ)*(7*g.S*g.R+1000000*(costInt g.S:ℝ)) ≤
      1000000000000*((a.delta:ℝ)+p.z-p.t) := by exact_mod_cast hd
  have he' : (p.t:ℝ)*(2000000*((g.S:ℝ)+costInt g.S)+11*g.S^2) ≤
      2000000000000*(a.eta:ℝ) := by exact_mod_cast he
  rw [cost_eq]
  unfold micro
  constructor <;> field_simp
  · linarith only [hd']
  linarith only [he']

def switchGuard (p : LightPlan) (a : Scalar) (f g : ShiftSpec) : Bool :=
  decide (0 < p.t ∧ p.t ≤ a.length ∧
    1000000000000*a.length^2 + f.H^2*p.t^2 ≤ 2000000000000*p.t^2 ∧
    f.cap = false ∧ f.z = 1250000 ∧ g.z = 3600000 ∧
    f.J*p.t ≤ 1000000*a.ordinary ∧ g.J*p.t ≤ 1000000*a.inverse)

lemma switch_valid {f g : ShiftSpec} (h : switchGuard p a f g = true) :
    1 ≤ a.length/(p.t:ℝ) ∧ (a.length/(p.t:ℝ))^2 + (micro f.H)^2 ≤ 2 ∧
    f.cap = false ∧ micro f.z = 1.25 ∧ micro g.z = 3.6 ∧
    micro f.J ≤ a.ordinary/(p.t:ℝ) ∧ micro g.J ≤ a.inverse/(p.t:ℝ) := by
  obtain ⟨ht,hl,hh,hc,hf,hg,hj,hk⟩ := of_decide_eq_true h
  have hh' : 1000000000000*(a.length:ℝ)^2 + (f.H:ℝ)^2*p.t^2 ≤
      2000000000000*(p.t:ℝ)^2 := by exact_mod_cast hh
  unfold micro
  refine ⟨(one_le_div (by positivity)).mpr (by exact_mod_cast hl),?_,hc,
    by norm_num [hf],by norm_num [hg],?_,?_⟩
  · field_simp
    linarith only [hh']
  · rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (1000000:ℝ)]
    exact_mod_cast hj
  rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (1000000:ℝ)]
  exact_mod_cast hk

end Halfspace.Two.Test
