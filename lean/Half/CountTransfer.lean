import Half.CountWalk
import Half.YbFourth

/-! # Transfer a quadratic cost in the number of triples to ties -/
namespace Halfspace.Two.Count
open G Y Finset
noncomputable section

def price (a b c x : ℝ) := a + b*x^2 + (c/3)*(x^4+2*x^2)

lemma walk_price (a b c : ℝ) (t : ℕ) : walk t (price a b c) = a + b*t + c*t^2 := by
  unfold walk price total
  simp only [Ex_add,Ex_mul_left,Ex_const,Ex_sq,Ex_four,dot,one_pow,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring

lemma on_price (a b c : ℝ) (h m : ℕ) :
    onTie h m (price a b c) =
      a*tieMass h m + b*moment h m 2 + (c/3)*(moment h m 4 + 2*moment h m 2) := by
  rw [onTie,← tie_eq,moment,moment,← mul,← mul,← mul,← add,← add,← mul,← add]
  apply same
  intro x y
  unfold price
  ring

def t₁ (h m : ℕ) := (h:ℝ)*m/2*ratio h m
def t₂ (h m : ℕ) :=
  let M := (m:ℝ)/2
  (h*M*(M-1)+(M+2-(M-1)*(M-1+2*h))*t₁ h m)/3

lemma norm₂ {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m) (he : Even m) :
    moment h m 2 = tieMass h m * t₁ h m := by
  rw [moment₂ hh (by omega),t₁,ratio]
  have hp : 0 < tieMass h m := tie_pos hm he
  field_simp

lemma transfer {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m) (he : Even m)
    (f : ℝ → ℝ) (a b c : ℝ)
    (hw : ∀ t, Admissible h m t → a+b*t+c*t^2 ≤ walk t f) :
    tieMass h m*(a+b*t₁ h m+c*t₂ h m) ≤ onTie h m f := by
  have hs := walk_test he (h := h) (fun x => f x-price a b c x) (by
    intro t ht
    rw [walk,Ex_sub]
    change 0 ≤ walk t f - walk t (price a b c)
    rw [walk_price]
    exact sub_nonneg.mpr (hw t ht))
  simp only [onTie,sub_mul,sub] at hs
  change 0 ≤ onTie h m f - onTie h m (price a b c) at hs
  rw [on_price,fourth hh hm,norm₂ hh hm he] at hs
  unfold t₂
  linarith only [hs]

end
end Halfspace.Two.Count
