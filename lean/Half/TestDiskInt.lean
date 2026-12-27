import Half.TestWindow

/-! # Integer tests for projection disks

Frequencies and projected lengths use millionths. A squared-distance
lower bound uses trillionths. The upper bound on the linear functional
is left as a numerator with the fixed factor 6283186 in the denominator.
-/
namespace Halfspace.Two.Test
noncomputable section
def micro (x : ℤ) := (x:ℝ)/1000000
def pico (x : ℤ) := (x:ℝ)/1000000000000
end

def diskGuard (j y z a u : ℤ) : Bool :=
  let q := y^2+z^2
  decide ((0 ≤ u ∧ j*q*6283186^2 ≤ u^2) ∨
    (6283186*y*a ≤ 1000000*u ∧ 6283186*q*a ≤ 1000000*y*u ∧
      (1000000000000*j-a^2)*z^2*6283186^2 ≤ (1000000*u-6283186*y*a)^2))

lemma disk_valid {j y z a u : ℤ} (h : diskGuard j y z a u = true) :
    DiskTest j (micro y) (micro z) (micro a) ((u:ℝ)/6283186000000) := by
  unfold DiskTest micro
  rcases of_decide_eq_true h with ⟨hp,hq⟩|⟨ha,hb,hc⟩
  · left
    have he : (j:ℝ)*(y^2+z^2)*6283186^2 ≤ (u:ℝ)^2 := by exact_mod_cast hq
    exact ⟨by positivity,by linarith only [he]⟩
  right
  have h₁ : 6283186*(y:ℝ)*a ≤ 1000000*(u:ℝ) := by exact_mod_cast ha
  have h₂ : 6283186*((y:ℝ)^2+z^2)*a ≤ 1000000*(y:ℝ)*u := by exact_mod_cast hb
  have h₃ : (1000000000000*(j:ℝ)-a^2)*z^2*6283186^2 ≤
      (1000000*(u:ℝ)-6283186*y*a)^2 := by exact_mod_cast hc
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

def projGuard (cap : Bool) (i : ℕ) (H V x y z D : ℤ) : Bool :=
  let j := 2*(i:ℤ)
  let a := if i = 1 then H else (i:ℤ)*V
  let u := x^2+z^2+3141590^2*j-D
  diskGuard j y z a u || (cap && decide (i = 1 ∧
    6283186*(y*a+z*1115000) ≤ 1000000*u))

lemma proj_valid {cap : Bool} {i : ℕ} {H V x y z D : ℤ}
    (h : projGuard cap i H V x y z D = true) :
    projectionTest cap (2*(i:ℝ)) (micro H) (micro V) (micro x) (micro y) (micro z) (pico D) := by
  let j := 2*(i:ℤ)
  let a := if i = 1 then H else (i:ℤ)*V
  let u := x^2+z^2+3141590^2*j-D
  have ha : (if 2*(i:ℝ) = 2 then micro H else 2*i*micro V/2) = micro a := by
    by_cases hi : i = 1
    · norm_num [a,hi]
    have hn : 2*(i:ℝ) ≠ 2 := by
      have hne : (i:ℝ) ≠ 1 := by exact_mod_cast hi
      exact fun he => hne (by linarith)
    rw [ite_eq_right hn]
    simp only [a,ite_eq_right hi,micro,Int.cast_mul,Int.cast_natCast]
    ring
  have hu : (micro x^2+micro z^2+3.14159^2*(2*i)-pico D)/(2*3.141593) =
      (u:ℝ)/6283186000000 := by
    unfold u j micro pico
    push_cast
    ring
  unfold projectionTest
  dsimp only
  rw [ha,hu]
  rcases Bool.or_eq_true_iff.mp h with hg|hg
  · left
    have he := disk_valid (j := j) (a := a) (u := u) hg
    simpa [j] using he
  obtain ⟨hc,hg⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hi,hq⟩ := of_decide_eq_true hg
  have he : 6283186*((y:ℝ)*a+z*1115000) ≤ 1000000*(u:ℝ) := by exact_mod_cast hq
  right
  refine ⟨hc,by norm_num [hi],?_⟩
  unfold micro
  linarith only [he]

end Halfspace.Two.Test
