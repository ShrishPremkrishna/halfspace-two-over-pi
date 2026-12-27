import Half.ListSwitch
import Half.ListMoment

/-! # Cancellation of a pair on every tie

The equality of the two tie counts certifies the sign relation directly.
No classification of the other weights by parity is required. -/
namespace Halfspace.Two.Test
open Finset Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b u : Fin n → ℝ} {t q D y : ℝ}

namespace PairData
variable (a : PairData b)

lemma all_cancel_on_ties (h : prob (a.merge k) = 2 * prob k) :
    ∀ x, lin (vec k) x = 0 → lin b x = 0 := by
  have he := a.expectation k 0 (fun _ => 1)
  change 2 * _ = prob (a.merge k) at he
  rw [h] at he
  let f := fun x => if lin (vec k) x = 0 then
    1 - (if lin b x = 0 then (1:ℝ) else 0) else 0
  have hf : Ex f = 0 := by
    have hf' : Ex f = prob k -
        ties k (fun x => 1 * (if lin b x = 0 then 1 else 0)) := by
      rw [prob,ties,ties,← Ex_sub]
      apply Ex_congr
      intro x
      by_cases hx : lin (vec k) x = 0 <;> simp [f,hx]
    linarith only [hf',he]
  have hn : ∀ x ∈ univ, 0 ≤ f x := by
    intro x _
    unfold f
    split_ifs <;> norm_num
  have hz := (sum_eq_zero_iff_of_nonneg hn).mp
    ((div_eq_zero_iff.mp hf).resolve_right (by positivity))
  intro x hx
  by_contra h'
  simpa [f,hx,h'] using hz x (mem_univ _)

lemma lift_moment (hd : 0 < mass (a.merge k)) (hp : prob (a.merge k) = 2 * prob k)
    (ho : dot (vec k) u = 0) (hu : dot u u = 1) (hb : dot b u = 0)
    (hy : ∀ v, dot (vec (a.merge k)) v = 0 → dot v v = 1 → y ≤ absMean (a.merge k) v) :
    prob k * y ≤ ties k (fun x => |lin u x|) := by
  obtain ⟨v,hv,hn,he⟩ := a.remainder hd ho hu hb
  have h := mul_le_mul_of_nonneg_left (hy v hv hn) (prob_nonneg (a.merge k))
  have hs : prob (a.merge k) * y ≤ ties (a.merge k) (fun x => |lin v x|) := by
    by_cases h0 : prob (a.merge k) = 0
    · rw [h0,zero_mul]
      exact Ex_nonneg fun x => by split <;> positivity
    rwa [absMean,cond,mul_div_cancel₀ _ h0] at h
  have hc := le_of_mul_le_mul_left he (norm_pos hd)
  have hh := hs.trans hc
  rw [hp,← a.expectation k u (fun z => |z|)] at hh
  have heq : ties k (fun x => |lin u x| * (if lin b x = 0 then 1 else 0)) =
      ties k (fun x => |lin u x|) := by
    apply Ex_congr
    intro x
    split
    · simp [a.all_cancel_on_ties hp x ‹_›]
    · rfl
  rw [heq] at hh
  linarith only [hh]
end PairData

theorem stable_pair (a : PairData b) (hb : IsPair b) (hd : 0 < mass k)
    (hd' : 0 < mass (a.merge k)) (hp : prob (a.merge k) = 2 * prob k)
    (hz : 0 < prob (a.merge k)) (hn : 0 < length k b)
    (hg : ∀ x, lin (vec k) x ≠ 0 → 2 ≤ |lin (vec k) x|)
    (ht : 0 < t) (hq : 0 ≤ q) (hc : 0.70^2 * (1+(q*t)^2) ≤ t^2)
    (hs : 1 + |dot (vec k) b| / mass k ≤ q * length k b)
    (hcmp : √((mass k+t^2)*(2/π)) < F (vec k) + t*(prob k*y-D))
    (hD : ∀ u, dot (vec k) u = 0 → dot u u = 1 → dot b u = 0 → -D ≤ drift k u)
    (hy : ∀ v, dot (vec (a.merge k)) v = 0 → dot v v = 1 → y ≤ absMean (a.merge k) v) :
    Stable k 0.70 := by
  obtain ⟨x,hx,_⟩ := a.joint hz
  refine stable_off_direction hd (direction_unit hn) (direction_perp hd b) ?_ ⟨x,hx⟩
    ht hq hc ?_ hcmp ?_
  · intro x hx
    rw [direction_lin hx,a.all_cancel_on_ties hp x hx,mul_zero]
  · have h := direction_limited (r := 0.70*q) hd hn hb hg (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (by norm_num))
    intro x hx
    linarith only [h x hx]
  intro u ho hu hperp
  have hbu := direction_orth hn ho hperp
  linarith only [hD u ho hu hbu,a.lift_moment hd' hp ho hu hbu hy]

end
end Halfspace.Two.Test
