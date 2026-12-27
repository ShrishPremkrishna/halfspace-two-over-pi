import Half.FlatPairs
import Half.YcRetain
import Half.SmallBlocks

/-! # The balanced four-slice, including free signs -/
namespace Halfspace.Y
open Real Finset
variable {q : ℕ} {a : Fin 4 → ℝ} {b : Fin q → ℝ}

lemma Deficit.no_free_pair (h : Deficit a b 0.726) (i j : Fin q) (hij : i ≠ j) :
    |b i| + |b j| < 1.1 := by
  obtain ⟨s,hs,hs'⟩ := pick_sign (b i)
  obtain ⟨t,ht,ht'⟩ := pick_sign (b j)
  have hb : (1:ℝ)/3 ≤ m0 4/2 := by
    rw [le_div_iff₀ (by norm_num)]
    apply le_sqrt_of_sq_le
    norm_num
  have ha : (0.707:ℝ) ≤ 1/√2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ht0 : 0.66 ≤ √(1-(0.75:ℝ)^2) := le_sqrt_of_sq_le (by norm_num)
  have hx := h.fixed (free_data (by decide) (by decide) hij hs ht) (by decide) (by decide)
    (r := 0.75) (by norm_num) (by norm_num) (by linarith)
    (by linarith [mul_le_mul ht0 hb (by norm_num) (sqrt_nonneg _)])
    (limited_free (by decide) hs ht (by norm_num))
  rw [dot_zero_right,zero_add,dot_add_right,dot_at,dot_at,hs',ht',
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hx
  linarith [show √2 ≤ 1.42 from sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩]

lemma Deficit.shifted_bound (h : Deficit a b 0.726) (hb : 0.8^2 ≤ dot b b) (s : ℝ) :
    0.74 * √(s^2 + dot b b) ≤ G.shifted b s := by
  rw [G.shifted_cons]
  let v : Fin (q+1) → ℝ := Fin.cons s b
  have he : dot v v = s^2 + dot b b := by simp [v, dot_succ, sq]
  have hv : v ≠ 0 := by
    rw [Ne, ← dot_self_eq_zero, he]
    nlinarith
  have ht := hat_pos hv
  rw [← he]
  by_contra! hm
  have hl : Ex (fun x => |lin (hat v) x|) < 0.74 := by
    simp only [hat,lin_smul,abs_mul,abs_of_pos (inv_pos.mpr ht),Ex_mul_left]
    rw [inv_mul_lt_iff₀ ht, mul_comm]
    exact hm
  obtain ⟨i,j,hij,hp⟩ := G.large_pair ((dot_self_eq _).symm.trans (hat_self hv)) hl
  simp only [hat,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht)] at hp
  rw [← mul_add,lt_inv_mul_iff₀ ht,he] at hp
  have hs (k : Fin q) : |s| + |b k| ≤ √(s^2 + dot b b)*1.4 := by
    have hk := (free_single a b k).trans h.mean.le
    have hu : |s| + 0.726 ≤ √(s^2 + dot b b)*1.4 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, sq_sqrt (by positivity)]
      nlinarith [sq_abs s, sq_nonneg (0.96*|s| - 0.726)]
    linarith
  have hv' : 0.8 ≤ √(s^2 + dot b b) := le_sqrt_of_sq_le (by nlinarith)
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact hij rfl
  · simp only [v,Fin.cons_zero,Fin.cons_succ] at hp
    exact hp.not_ge (hs _)
  · simp only [v,Fin.cons_zero,Fin.cons_succ] at hp
    rw [add_comm _ |s|] at hp
    exact hp.not_ge (hs _)
  · rename_i i j
    simp only [v,Fin.cons_succ] at hp
    linarith [h.no_free_pair i j (fun e => hij (congrArg _ e))]

end Halfspace.Y

namespace Halfspace.G
open Real Finset
variable {q : ℕ}

private lemma chord {b x D : ℝ} (_hb : 0 ≤ b) (hx : √(x^2+b^2) + b ≤ D) :
    x^2 ≤ D*(√(x^2+b^2)-b) := by
  have hl : b ≤ √(x^2+b^2) := le_sqrt_of_sq_le (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hl),sq_sqrt (by positivity : 0 ≤ x^2+b^2)]

lemma four_scalar714 {a : Fin 4 → ℝ} {v : Fin q → ℝ} (h : Y.Deficit a v 0.726)
    (s x y : ℝ) (hs : |x| ≤ s) (hy : |y| ≤ s)
    (he : s^2+x^2+y^2 = 4*(1-dot v v))
    (hm : shifted v s + shifted v x + shifted v y < 3*0.726) :
    1 < s ∧ 1 - s^2/4 < 0.2^2 := by
  let b := √(dot v v)
  have hb : 0 ≤ b := sqrt_nonneg _
  have hb2 : b^2 = dot v v := sq_sqrt (dot_self_nonneg _)
  rw [← hb2] at he
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg x, sq_nonneg y]
  have h0 : 0 ≤ s := (abs_nonneg _).trans hs
  have hl (u : ℝ) : √(u^2 + b^2) ≤ √2 * shifted v u := by
    rw [hb2, mul_comm, ← div_le_iff₀ (by positivity)]
    exact shifted_lower v u
  have hs1 : 1 < s := by
    by_contra! h1
    rcases le_total b 0.8 with hh | hh
    · have ch (u : ℝ) (hu : |u| ≤ 1) :
          u^2 ≤ (1+1.36*b)*(√(u^2+b^2)-b) := by
        apply chord hb
        have hi : √(u^2+b^2) ≤ 1+0.36*b := by
          rw [sqrt_le_left (by positivity)]
          nlinarith [sq_abs u, abs_nonneg u, mul_nonneg hb (sub_nonneg.mpr hh)]
        linarith
      have ht : √(s^2+b^2)+√(x^2+b^2)+√(y^2+b^2) ≤ 3.081 := by
        have h2 : √2 ≤ 1.4143 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
        linarith only [hl s,hl x,hl y,h2,mul_le_mul_of_nonneg_left hm.le (sqrt_nonneg 2)]
      linarith only [he, ch s (by rwa [abs_of_nonneg h0]),ch x (hs.trans h1),ch y (hy.trans h1),
        mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+1.36*b by positivity), hh,sq_nonneg (b-0.8)]
    · have ch (u : ℝ) (hu : u^2 ≤ 4*(1-b^2)) :
          u^2 ≤ 2.4*(√(u^2+b^2)-b) := by
        apply chord hb
        have hi : √(u^2+b^2) ≤ 2.4-b := by
          rw [sqrt_le_left (by linarith)]
          nlinarith [sq_nonneg (b-0.8)]
        linarith
      have hb' : 0.8^2 ≤ dot v v := by rw [← hb2]; nlinarith
      have hh' (u : ℝ) := h.shifted_bound hb' u
      simp only [← hb2] at hh'
      linarith only [hm, hh' s, hh' x, hh' y, he,
        ch s (by nlinarith), ch x (by nlinarith), ch y (by nlinarith),
        mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hb1)]
  refine ⟨hs1, ?_⟩
  let r := √(1-s^2/4)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : r^2 = 1-s^2/4 := sq_sqrt (by nlinarith [sq_nonneg b, sq_nonneg x, sq_nonneg y])
  have hxy : 2*r ≤ √(x^2+b^2)+√(y^2+b^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hx : b ≤ √(x^2+b^2) := le_sqrt_of_sq_le (by nlinarith)
    have hy' : b ≤ √(y^2+b^2) := le_sqrt_of_sq_le (by nlinarith)
    linarith [sq_sqrt (by positivity : 0 ≤ x^2+b^2), sq_sqrt (by positivity : 0 ≤ y^2+b^2),
      mul_le_mul hx hy' hb (by positivity)]
  have hs2 : s ≤ shifted v s := (le_abs_self s).trans (shifted_abs _ _)
  have hi : 2*r < √2*(2.178-s) := by
    linarith only [hxy,hl x,hl y,mul_lt_mul_of_pos_left (by linarith only [hs2,hm] :
      shifted v x + shifted v y < 2.178-s) (by positivity : 0 < √2)]
  have hh := pow_lt_pow_left₀ hi (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow (√2), sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hh
  by_contra! hu
  have hs' : s ≤ 1.96 := by nlinarith
  linarith only [hh,hr2,mul_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr hs'),hs1,hs']

end Halfspace.G
