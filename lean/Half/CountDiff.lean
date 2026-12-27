import Half.MixedSupport

/-! # Difference identities for the heavy and light sums

Use the average and difference in a single sign. All formulas hold
before choosing the test function, including at the support endpoints. -/
namespace Halfspace.Two.Count
open Real Finset G
noncomputable section
variable {h m : ℕ}

def mean (h m : ℕ) (f : ℝ → ℝ → ℝ) :=
  Ex fun x : Cube h => Ex fun y : Cube m => f (total x) (total y)

def a (f : ℝ → ℝ → ℝ) (x y : ℝ) := (f (1+x) y+f (-1+x) y)/2
def b (f : ℝ → ℝ → ℝ) (x y : ℝ) := (f x (1+y)+f x (-1+y))/2
def d (f : ℝ → ℝ → ℝ) (x y : ℝ) := (f (1+x) y-f (-1+x) y)/2
def e (f : ℝ → ℝ → ℝ) (x y : ℝ) := (f x (1+y)-f x (-1+y))/2

lemma add (f g : ℝ → ℝ → ℝ) :
    mean h m (fun x y => f x y+g x y) = mean h m f+mean h m g := by simp only [mean,Ex_add]
lemma sub (f g : ℝ → ℝ → ℝ) :
    mean h m (fun x y => f x y-g x y) = mean h m f-mean h m g := by simp only [mean,Ex_sub]
lemma mul (c : ℝ) (f : ℝ → ℝ → ℝ) :
    mean h m (fun x y => c*f x y) = c*mean h m f := by simp only [mean,Ex_mul_left]
lemma same {f g : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y=g x y) : mean h m f = mean h m g :=
  congrArg _ (funext fun x => funext (hf x))

lemma heavy (f : ℝ → ℝ → ℝ) : mean (h+1) m f = mean h m (a f) := by
  unfold mean
  rw [Ex_succ]
  simp only [a,total,lin_cons,sg,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_neg_one,Fin.tail_def,Ex_div,Ex_add]

lemma light (f : ℝ → ℝ → ℝ) : mean h (m+1) f = mean h m (b f) := by
  unfold mean
  apply Ex_congr
  intro x
  rw [Ex_succ]
  simp only [b,total,lin_cons,sg,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_neg_one,Fin.tail_def]

lemma first (f : ℝ → ℝ → ℝ) : mean (h+1) m (fun x y => x*f x y) =
    (h+1:ℝ)*mean h m (d f) := by
  induction h generalizing f with
  | zero =>
    rw [heavy]
    simp only [mean,ex_empty,total,lin,univ_eq_empty,sum_empty,Nat.cast_zero,zero_add,
      one_mul]
    apply Ex_congr
    intro y
    simp only [a,d,add_zero,one_mul,neg_one_mul,sub_eq_add_neg]
  | succ h ih =>
    have hx : a (fun x y => x*f x y) = fun x y => x*a f x y+d f x y := by
      funext x y; unfold a d; ring
    have hy : d (a f) = a (d f) := by funext x y; unfold a d; ring_nf
    rw [heavy,hx,add,ih,hy,← heavy]
    push_cast
    ring

lemma second_first (f : ℝ → ℝ → ℝ) : mean h (m+1) (fun x y => y*f x y) =
    (m+1:ℝ)*mean h m (e f) := by
  induction m generalizing f with
  | zero =>
    rw [light]
    simp only [mean,ex_empty,total,lin,univ_eq_empty,sum_empty,Nat.cast_zero,zero_add,
      one_mul]
    apply Ex_congr
    intro x
    simp only [b,e,add_zero,one_mul,neg_one_mul,sub_eq_add_neg]
  | succ m ih =>
    have hx : b (fun x y => y*f x y) = fun x y => y*b f x y+e f x y := by
      funext x y; unfold b e; ring
    have hy : e (b f) = b (e f) := by funext x y; unfold b e; ring_nf
    rw [light,hx,add,ih,hy,← light]
    push_cast
    ring

lemma square (f : ℝ → ℝ → ℝ) :
    mean (h+2) m (fun x y => x^2*f x y) = (h+2:ℝ)^2*mean (h+2) m f -
      (h+2:ℝ)*(h+1:ℝ)*mean h m f := by
  have hx : d (fun x y => x*f x y) = fun x y => x*d f x y+a f x y := by
    funext x y; unfold a d; ring
  have hy : d (d f) = fun x y => a (a f) x y-f x y := by
    funext x y; unfold a d
    rw [show -1+(1+x)=x by ring,show 1+(-1+x)=x by ring]; ring
  simp only [sq, mul_assoc]
  rw [first,hx,add,first,hy,sub,← heavy,← heavy]
  push_cast
  ring

def lift (f : ℝ → ℝ) (x y : ℝ) := f (2*x+y)

lemma cross (f : ℝ → ℝ) :
    mean (h+1) (m+1) (fun x y => x*(y*lift f x y)) =
    (h+1:ℝ)*(m+1:ℝ)*(mean (h+1) (m+1) (lift f)-mean h (m+1) (lift f)) := by
  have hx : d (fun x y => y*lift f x y) = fun x y => y*d (lift f) x y := by
    funext x y; unfold d; ring
  have hy : e (d (lift f)) = fun x y => b (a (lift f)) x y-b (lift f) x y := by
    funext x y; unfold a b d e lift; ring_nf
  rw [first,hx,second_first,hy,sub,← light,← heavy,← light]
  ring

end
end Halfspace.Two.Count
