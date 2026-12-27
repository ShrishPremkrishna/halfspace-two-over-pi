import Half.CountStrict

/-! # A positive deletion identity on the mixed tie slice

Mark a cancelling triple or an opposite heavy pair. Choose the relative
weight of a pair so that the total weight is constant at every tie. -/
namespace Halfspace.Two.Count
open G
noncomputable section

def onTie (h m : ℕ) (f : ℝ → ℝ) := mean h m (fun x y => f x*lift zeroAt x y)
def marked (h m : ℕ) (f : ℝ → ℝ) (x y : ℝ) :=
  ((h:ℝ)-x)*(((m:ℝ)+y)*(((m:ℝ)-2+y)*(f x*lift zeroAt x y)))

lemma mark_one (h m : ℕ) (f : ℝ → ℝ) :
    mean (h+1) (m+2) (marked (h+1) (m+2) f) =
    (h+1:ℝ)*((m+2:ℝ)*((m+1:ℝ)*onTie h m (fun x => f (-1+x)))) := by
  unfold marked
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_ofNat,mark_heavy]
  have hl := mark_light (h := h) (m := m+1) (fun x y =>
    ((m:ℝ)+1+1-2+y)*(f (-1+x)*lift zeroAt (-1+x) y))
  push_cast at hl
  rw [show (m:ℝ)+2=(m:ℝ)+1+1 by ring,hl]
  have eq (y : ℝ) : (m:ℝ)+1+1-2+(1+y) = m+1+y := by ring
  simp only [eq]
  rw [mark_light]
  have adj (x y : ℝ) : lift zeroAt (-1+x) (1+(1+y)) = lift zeroAt x y := by
    unfold lift; rw [show 2*(-1+x)+(1+(1+y)) = 2*x+y by ring]
  simp only [adj,onTie]

def shift (f : ℝ → ℝ) (x : ℝ) := (f (1+x)+f (-1+x))/2

lemma both (h m : ℕ) (f : ℝ → ℝ) :
    mean (h+1) (m+2) (fun x y => marked (h+1) (m+2) f x y +
      marked (h+1) (m+2) (fun z => f (-z)) (-x) (-y)) =
      2*(h+1:ℝ)*(m+2:ℝ)*(m+1:ℝ)*onTie h m (shift f) := by
  rw [add,reflect,mark_one,mark_one]
  have hr : onTie h m (fun x => f (-(-1+x))) = onTie h m (fun x => f (1+x)) := by
    rw [onTie,onTie,← reflect]
    apply same
    intro x y
    unfold lift zeroAt
    simp only [show -(-1+ -x)=1+x by ring,show 2*(-x)+ -y= -(2*x+y) by ring,neg_eq_zero]
  have hs : onTie h m (shift f) =
      (1/2)*(onTie h m (fun x => f (1+x)) + onTie h m (fun x => f (-1+x))) := by
    rw [onTie,onTie,onTie,← add,← mul]
    apply same
    intro x y
    unfold shift; ring
  rw [hr,hs]
  ring

lemma weight (h m : ℕ) (f : ℝ → ℝ) (x y : ℝ) :
    marked h m f x y + marked h m (fun z => f (-z)) (-x) (-y) =
      2*h*m*(m-2)*(f x*lift zeroAt x y) +
      8*((h:ℝ)+m-1)*(x^2*(f x*lift zeroAt x y)) := by
  unfold marked lift zeroAt
  simp only [neg_neg,show 2*(-x)+ -y= -(2*x+y) by ring,neg_eq_zero]
  split_ifs with he
  · rw [show y = -2*x by linarith]; ring
  · ring

lemma deletion (h m : ℕ) (f : ℝ → ℝ) :
    let H := (h:ℝ)+2
    let L := (m:ℝ)+2
    (2*H*L*(L-2)+8*(H+L-1)*H^2)*onTie (h+2) (m+2) f =
      2*H*L*(L-1)*onTie (h+1) m (shift f) +
      8*(H+L-1)*H*(H-1)*onTie h (m+2) f := by
  have hb := both (h+1) m f
  simp only [weight,add,mul] at hb
  rw [square] at hb
  push_cast at hb
  intro H L
  unfold H L onTie
  unfold onTie at hb
  linarith only [hb]

end
end Halfspace.Two.Count
