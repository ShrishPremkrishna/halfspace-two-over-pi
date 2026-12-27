import Half.TestDiskInt

/-! # Exponential upper bounds by sixteen outward-rounded squarings

Use 1/(1+t) ≥ exp(-t) on a nonnegative reduced argument, then square
back on an integer grid with denominator 10^12.
-/
namespace Halfspace.Two.Test
open Real

def ceilQ (a b : ℤ) := a/b+1

lemma ceilQ_valid (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a:ℝ)/b ≤ ceilQ a b := by
  rw [div_le_iff₀ (by positivity)]
  have hi : a ≤ (a/b+1)*b := by
    have h := Int.emod_lt_of_pos a hb
    have he := Int.emod_add_mul_ediv a b
    linarith
  unfold ceilQ
  exact_mod_cast hi

def squareUp : ℕ → ℤ → ℤ
  | 0, a => a
  | n+1, a => squareUp n (ceilQ (a*a) 1000000000000)

lemma squareUp_valid (n : ℕ) {a : ℤ} {x : ℝ} (hx : 0 ≤ x) (ha : x ≤ pico a) :
    x^(2^n) ≤ pico (squareUp n a) := by
  induction n generalizing a x with
  | zero => simpa [squareUp] using ha
  | succ n ih =>
    rw [pow_succ',pow_mul,squareUp]
    refine ih (sq_nonneg _) ((pow_le_pow_left₀ hx ha 2).trans ?_)
    have h := ceilQ_valid (a*a) (by norm_num : (0:ℤ) < 1000000000000)
    rw [Int.cast_mul] at h
    unfold pico
    push_cast at h
    linarith only [h]

def upperExp (D : ℤ) : ℤ :=
  squareUp 16 (ceilQ (131072*1000000000000^2) (131072*1000000000000+D))

lemma upperExp_valid {D : ℤ} (hd : 0 ≤ D) : exp (-(pico D)/2) ≤ pico (upperExp D) := by
  let t := pico D / 131072
  have ht : 0 ≤ t := by unfold t pico; positivity
  have he : exp (-(pico D)/2) = exp (-t) ^ ((2:ℕ)^16) := by
    rw [← exp_natCast_mul]
    unfold t
    congr 1
    norm_num
    ring
  rw [he]
  apply squareUp_valid _ (exp_pos _).le
  rw [exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity : 0 < t+1) (add_one_le_exp t)).trans ?_
  have h := ceilQ_valid (131072*1000000000000^2)
    (show 0 < 131072*1000000000000+D by omega)
  let q := ceilQ (131072*1000000000000^2) (131072*1000000000000+D)
  change 1 / (t+1) ≤ (q:ℝ)/1000000000000
  change (_:ℝ) ≤ (q:ℝ) at h
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold t pico
  linarith only [h]

end Halfspace.Two.Test
