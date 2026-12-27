import Half.TestMidResult

/-! # Closing the unbounded part of the intermediate range

Three bins suffice. The lower end of a pair bin bounds the energy
from above in terms of the largest weight.
-/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b R L : ℝ}

def MiddlePass (k : Fin n → ℤ) (L : ℝ) : Prop :=
  (PairLimit k 0.28 ∧ 0.062*mass k+0.365*√(sixthError k)+5 < 0.116*L) ∨
  (PairLimit k 0.35 ∧ 0.068*mass k+0.365*√(sixthError k)+5 < 0.116*L) ∨
  0.087*mass k+0.365*√(sixthError k)+5 < 0.116*L

namespace MidData
variable (h : MidData k b R)
include h

lemma sixth_le : sixthError k ≤ b^2*((R-1)*mass k) := by
  have he (i : Fin n) : vec k i ^ 2 * (vec k i ^ 2-1)^2 ≤
      b^2*(vec k i ^ 4-vec k i ^ 2) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2
    rw [sq_abs] at hs
    have hh : vec k i ^ 2 ≤ vec k i ^ 4 := int_sq_gap (k i)
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hs),hh]
  refine (sum_le_sum (s := univ) fun i _ => he i).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib,h.fourth,← dot_self_eq]
  unfold mass
  ring

lemma lower_bin {H : ℝ} (hH : 0 ≤ H) (hp : ¬PairLimit k H) : H^2*mass k < 4*b^2 := by
  unfold PairLimit at hp
  push Not at hp
  obtain ⟨i,j,_,he⟩ := hp
  have hx : H*√(mass k) < 2*b := by linarith only [he,h.bound i,h.bound j]
  have hs := pow_lt_pow_left₀ hx (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,sq_sqrt h.pos.le,mul_pow] at hs
  linarith only [hs]

lemma automatic (hl : 61*b^2 ≤ (R-1)*mass k) : MiddlePass k ((R-1)*mass k) := by
  let L := (R-1)*mass k
  have hb : 9 ≤ b^2 := by nlinarith only [h.three]
  have hp : 549 ≤ L := by unfold L; linarith only [hb,hl]
  have hn : 0 < L := by linarith
  have he : √(sixthError k) ≤ 0.129*L := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,h.sixth_le.trans ?_⟩
    change b^2*L ≤ _
    change 61*b^2 ≤ L at hl
    linarith only [mul_le_mul_of_nonneg_right hl hn.le,sq_nonneg L]
  unfold MiddlePass
  unfold L at *
  by_cases hh : PairLimit k 0.28
  · exact .inl ⟨hh,by linarith only [hp,he,mul_le_mul_of_nonneg_right h.lo h.pos.le]⟩
  right
  by_cases ht : PairLimit k 0.35
  · exact .inl ⟨ht,by linarith only [hp,he,hl,h.lower_bin (by norm_num) hh]⟩
  exact .inr (by linarith only [hp,he,hl,h.lower_bin (by norm_num) ht])

theorem stable (hp : MiddlePass k ((R-1)*mass k)) : Stable k 0.70 := by
  rcases hp with ⟨hp,hs⟩|⟨hp,hs⟩|hs
  · exact h.bin28 hp hs
  · exact h.bin35 hp hs
  exact h.bin50 hs

end MidData

theorem uniform_middle (he : EvenForm k) (hd : 162 ≤ mass k)
    (hb : 3 ≤ b) (hm : ∀ i, |vec k i| ≤ b) (ha : ∃ i, |vec k i| = b)
    (hq : 24 ≤ odds k) (hs : 16*b^2 ≤ mass k)
    (hl : 2.1*mass k ≤ ∑ i, vec k i ^ 4) (hr : ∑ i, vec k i ^ 4 ≤ 4.2*mass k)
    (hp : 61*b^2 ≤ (∑ i, vec k i ^ 4)-mass k ∨
      MiddlePass k ((∑ i, vec k i ^ 4)-mass k)) : Stable k 0.70 := by
  have hn : 0 < mass k := by linarith
  have h : MidData k b (ratio k) := ⟨⟨hd,he,hr,hq⟩,hb,hm,ha,hs,
    (div_mul_cancel₀ _ hn.ne').symm,(le_div_iff₀ hn).mpr hl,(div_le_iff₀ hn).mpr hr⟩
  rw [show (∑ i, vec k i ^ 4)-mass k = (ratio k-1)*mass k by linarith only [h.fourth]] at hp
  exact h.stable (hp.elim h.automatic id)

end
end Halfspace.Two.Test
