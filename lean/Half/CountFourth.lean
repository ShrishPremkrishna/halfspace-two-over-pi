import Half.CountSecond

/-! # Mark one heavy and two lights with opposite signs

The marked triple cancels. Contract with the remaining heavy sum and
use symmetry, avoiding factorials and boundary cases. -/
namespace Halfspace.Two.Count
open G Real
noncomputable section
variable {h m : ℕ}

lemma reflect (f : ℝ → ℝ → ℝ) : mean h m (fun x y => f (-x) (-y)) = mean h m f := by
  unfold mean
  rw [← Ex_equiv neg]
  apply Ex_congr
  intro x
  rw [← Ex_equiv neg]
  simp only [total,lin_neg,neg_neg]

lemma mark_heavy (f : ℝ → ℝ → ℝ) :
    mean (h+1) m (fun x y => (h+1-x:ℝ)*f x y) =
      (h+1 : ℝ)*mean h m (fun x y => f (-1+x) y) := by
  simp only [sub_mul,sub,mul,first]
  rw [heavy,← mul_sub,← sub]
  refine congrArg _ (same fun x y => ?_)
  unfold a d
  ring

lemma mark_light (f : ℝ → ℝ → ℝ) :
    mean h (m+1) (fun x y => (m+1+y:ℝ)*f x y) =
      (m+1 : ℝ)*mean h m (fun x y => f x (1+y)) := by
  simp only [add_mul ((m:ℝ)+1),add,mul,second_first]
  rw [light,← mul_add,← add]
  refine congrArg _ (same fun x y => ?_)
  unfold b e
  ring

def mark (h m : ℕ) (x y : ℝ) := ((h:ℝ)-x)*(((m:ℝ)+y)*(((m:ℝ)-2+y)*
  ((x+1)*lift zeroAt x y)))

lemma unmark (h m : ℕ) : mean (h+1) (m+2) (mark (h+1) (m+2)) = 0 := by
  unfold mark
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_ofNat,mark_heavy]
  have hl := mark_light (h := h) (m := m+1) (fun x y =>
    ((m:ℝ)+1+1-2+y)*((-1+x+1)*lift zeroAt (-1+x) y))
  push_cast at hl
  rw [show (m:ℝ)+2=(m:ℝ)+1+1 by ring,hl]
  have eq (y : ℝ) : (m:ℝ)+1+1-2+(1+y) = m+1+y := by ring
  simp only [eq]
  rw [mark_light]
  have adj (x y : ℝ) : lift zeroAt (-1+x) (1+(1+y)) = lift zeroAt x y := by
    unfold lift; rw [show 2*(-1+x)+(1+(1+y)) = 2*x+y by ring]
  have hs := reflect (h := h) (m := m) (fun x y => x*lift zeroAt x y)
  have hj (x y : ℝ) : (-x)*lift zeroAt (-x) (-y) = -1*(x*lift zeroAt x y) := by
    unfold lift zeroAt
    simp only [show 2*(-x)+ -y = -(2*x+y) by ring,neg_eq_zero]
    ring
  simp only [hj,mul] at hs
  have hz : mean h m (fun x y => x*lift zeroAt x y) = 0 := by linarith only [hs]
  simp only [adj,show ∀ x : ℝ, -1+x+1=x from fun x => by ring,hz,mul_zero]

lemma fourth (hh : 0 < h) (hm : 2 ≤ m) :
    let M := (m:ℝ)/2
    moment h m 4 = h*M*(M-1)*tieMass h m +
      (M-(M-1)*(M-1+2*h))*moment h m 2 := by
  intro M
  have h0 : mean h m (mark h m) = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk,add_comm 2 k]
    exact unmark j k
  have hx (x y : ℝ) : mark h m x y + mark h m (-x) (-y) =
      8*(h*M*(M-1)*lift zeroAt x y +
        (M-(M-1)*(M-1+2*h))*(x^2*lift zeroAt x y) - x^4*lift zeroAt x y) := by
    unfold mark lift zeroAt
    simp only [show 2*(-x)+ -y = -(2*x+y) by ring,neg_eq_zero]
    split_ifs with hz
    · rw [show y = -2*x by linarith]; unfold M; ring
    · ring
  have h1 := same (h := h) (m := m) hx
  rw [add,reflect,h0,mul,sub,add,mul,mul,tie_eq] at h1
  unfold moment
  linarith only [h1]

end
end Halfspace.Two.Count
