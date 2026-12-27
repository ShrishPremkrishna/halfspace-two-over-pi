import Half.SelQ

/-! # Certified exponential upper bounds by rounded squaring -/

namespace Halfspace.Two.Sel.Q
open Real

def scale := 1000000000000

def fixed (n : ℕ) : Q := ⟨n,scale,by decide⟩
def roundUp (x : Q) := fixed (x.up scale)

def powerUp : ℕ → Q → Q
  | 0, x => roundUp x
  | n+1, x =>
    let y := powerUp n x
    roundUp (y.mul y)

lemma roundUp_ge (x : Q) : x.val ≤ x.roundUp.val := x.up_bound (by decide : 0 < scale)

lemma powerUp_ge (n : ℕ) (x : Q) : x.val^(2^n : ℕ) ≤ (powerUp n x).val := by
  induction n with
  | zero => simpa [powerUp] using x.roundUp_ge
  | succ n ih =>
    rw [powerUp, pow_succ, pow_mul]
    refine le_trans ?_ (roundUp_ge _)
    rw [val_mul, ← sq]
    exact pow_le_pow_left₀ (pow_nonneg x.nonneg _) ih _

def expUp (a b : Q) : Q :=
  let k := nat (2^16)
  if a.lt k then powerUp 16 (k.div ((k.add b).sub a)) else nat (3^(a.up 1))

lemma expUp_ge (a b : Q) : exp (a.val-b.val) ≤ (expUp a b).val := by
  let k : ℕ := 2^16
  have hk : (0:ℝ) < k := by unfold k; positivity
  change _ ≤ (if a.lt (nat k) then powerUp 16 ((nat k).div (((nat k).add b).sub a))
    else nat (3^(a.up 1))).val
  split
  next h =>
    rw [lt_iff,val_nat] at h
    have hd : 0 < (k:ℝ) + b.val - a.val := by linarith [b.nonneg]
    refine le_trans ?_ (powerUp_ge 16 _)
    rw [val_div, val_sub, val_add, val_nat, max_eq_left hd.le]
    have h₁ : exp ((a.val-b.val)/k) ≤ k/(k+b.val-a.val) := by
      have h₂ := one_sub_le_exp_neg ((a.val-b.val)/k)
      rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), sub_div' hk.ne'] at h₂
      rw [div_mul_eq_mul_div, div_le_iff₀ hk] at h₂
      rw [le_div_iff₀ hd]
      linarith only [h₂]
    have hu := pow_le_pow_left₀ (exp_pos _).le h₁ k
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hk.ne'] at hu
    exact hu
  next =>
    have he := up_bound a (by decide : 0 < 1)
    simp only [Nat.cast_one, div_one] at he
    have hh : a.val-b.val ≤ (a.up 1:ℝ)*1 := by linarith [b.nonneg]
    refine (exp_le_exp.mpr hh).trans ?_
    rw [exp_natCast_mul, val_nat, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _

def gaussUp (a b : Q) : Q :=
  expUp ((micro 4934900).mul a) ((micro 4934800).mul b)

lemma gaussUp_ge (a b : Q) : dropCost (b.val-a.val) ≤ (gaussUp a b).val := by
  refine (exp_le_exp.mpr ?_).trans (expUp_ge _ _)
  simp only [val_mul,val_micro]
  have h₀ : (4934800:ℝ)/1000000 ≤ π^2/2 := by nlinarith [pi_gt_d6]
  have h₁ : π^2/2 ≤ (4934900:ℝ)/1000000 := by nlinarith [pi_lt_d6, pi_pos]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h₀ b.nonneg, mul_le_mul_of_nonneg_right h₁ a.nonneg]

end Halfspace.Two.Sel.Q
