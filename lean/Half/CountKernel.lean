import Half.CountStrict
import Half.TwoLights

/-! # Central coefficients for the tie lower bound

Write v for one heavy sign, c=(1+v)/2 for two lights, s=1-c.
The coefficient of c^a s^b v^j is defined directly by differences. -/
namespace Halfspace.Two.Count.Kernel
open G Y
noncomputable section

def coeff : ℕ → ℕ → ℕ → ℝ
  | a, 0, j => tieMass j (2*a)
  | a, b+1, j => coeff a b j - coeff (a+1) b j

lemma s (a b j : ℕ) : coeff a (b+1) j = coeff a b j - coeff (a+1) b j := by
  rw [coeff]

lemma c (a b j : ℕ) : coeff (a+1) b j = (coeff a b j + coeff a b (j+1))/2 := by
  induction b generalizing a j with
  | zero =>
    simp only [coeff,← tie_eq,show 2*(a+1) = 2*a+2 by omega]
    rw [light,light,heavy,div_eq_mul_one_div,mul_comm _ (1/2:ℝ),← add,← mul]
    apply same
    intro x y
    unfold Count.a Count.b lift
    ring_nf
  | succ b ih =>
    rw [s,s,s,ih (a+1) j,ih a j,ih a (j+1)]
    ring

lemma ss (a b j : ℕ) : coeff a (b+2) j = coeff (a+2) b j - coeff a b (j+1) := by
  rw [s,s,s,c a b j]
  ring

lemma cs (a b j : ℕ) :
    coeff (a+1) (b+1) j = (coeff a b j - coeff a b (j+2))/4 := by
  rw [s,c (a+1),c a b j,c a b (j+1)]
  ring

lemma base (a : ℕ) : coeff a 0 0 = tie a := by
  rw [coeff,tie_zero (even_two_mul _),pn_even]

lemma even (r : ℕ) : coeff 0 0 (2*r) = tie r := by
  rw [coeff,tieMass,block_formula,← pn_even]
  have hz : total (Fin.elim0 : Cube 0) = 0 := by simp [total,lin]
  simp only [Nat.mul_zero,ex_empty,value,hz,add_zero,mul_eq_zero,OfNat.ofNat_ne_zero,
    false_or]
  simp only [total,block_zero (even_two_mul r),Ex_card,pn]

lemma odd (r : ℕ) : coeff 0 0 (2*r+1) = 0 := by
  rw [coeff,tieMass,block_formula]
  have hz : total (Fin.elim0 : Cube 0) = 0 := by simp [total,lin]
  have hn (x : Cube (2*r+1)) : total x ≠ 0 := by
    have hx := Lights.odd_gap (show Odd (2*r+1) from ⟨r,rfl⟩) x
    intro he
    rw [he,abs_zero] at hx
    linarith
  simp only [Nat.mul_zero,ex_empty,value,hz,add_zero,mul_eq_zero,OfNat.ofNat_ne_zero,
    false_or,hn,ite_false,Ex_const]

lemma diag_odd (b r : ℕ) : coeff b b (2*r+1) = 0 := by
  induction b generalizing r with
  | zero => exact odd r
  | succ b ih =>
    rw [cs,ih,show 2*r+1+2=2*(r+1)+1 by omega,ih]; ring

lemma diag₁ (r : ℕ) : coeff 1 1 (2*r) = tie r / (4*(2*r+2)) := by
  rw [cs,even,show 2*r+2=2*(r+1) by omega,even,tie_succ]
  field_simp; ring

lemma diag₂ (r : ℕ) : coeff 2 2 (2*r) = 3*tie r / (16*(2*r+2)*(2*r+4)) := by
  rw [cs,diag₁,show 2*r+2=2*(r+1) by omega,diag₁,tie_succ]
  push_cast; field_simp; ring

lemma diag₃ (r : ℕ) : coeff 3 3 (2*r) =
    15*tie r / (64*(2*r+2)*(2*r+4)*(2*r+6)) := by
  rw [cs,diag₂,show 2*r+2=2*(r+1) by omega,diag₂,tie_succ]
  push_cast; field_simp; ring

lemma diag₄ (r : ℕ) : coeff 4 4 (2*r) =
    105*tie r / (256*(2*r+2)*(2*r+4)*(2*r+6)*(2*r+8)) := by
  rw [cs,diag₃,show 2*r+2=2*(r+1) by omega,diag₃,tie_succ]
  push_cast; field_simp; ring

lemma nonneg {a : ℕ} (ha : 4 ≤ a) (j : ℕ) : 0 ≤ coeff a 4 j := by
  induction a, ha using Nat.le_induction generalizing j with
  | base =>
    rcases Nat.even_or_odd j with ⟨r,hr⟩|⟨r,hr⟩
    · rw [show j=2*r by omega,diag₄]
      have ht : 0 < tie r := pn_even r ▸ pn_pos (2*r)
      positivity
    · rw [hr,diag_odd]
  | succ a _ ih =>
    rw [c]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

end
end Halfspace.Two.Count.Kernel
