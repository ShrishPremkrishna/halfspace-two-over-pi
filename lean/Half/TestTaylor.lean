import Half.TestLightTest

/-! # Global cosine polynomials by alternating integration -/
namespace Halfspace.Two.Test
open Real
noncomputable section

private lemma rising {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hs : ∀ x, 0 ≤ x → 0 ≤ f' x) (hz : f 0 = 0)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have h : MonotoneOn f (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici _) (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => hs y (interior_subset hy))
  exact hz.ge.trans (h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

private lemma gap2 (x : ℝ) (_hx : 0 ≤ x) : 0 ≤ cos x - (1 - x^2/2) :=
  sub_nonneg.mpr one_sub_sq_div_two_le_cos

private lemma gap3 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ sin x - (x - x^3/6) := by
  refine rising (f := fun x => sin x - (x - x^3/6)) (f' := fun x => cos x - (1 - x^2/2))
    ?_ gap2 (by norm_num) x hx
  intro x
  convert (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)) using 1; ring

private lemma gap4 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (1 - x^2/2 + x^4/24) - cos x := by
  refine rising (f := fun x => (1 - x^2/2 + x^4/24) - cos x) (f' := fun x => sin x - (x - x^3/6))
    ?_ gap3 (by norm_num) x hx
  intro x
  convert (((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (Real.hasDerivAt_cos x) using 1; ring

private lemma gap5 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x - x^3/6 + x^5/120) - sin x := by
  refine rising (f := fun x => (x - x^3/6 + x^5/120) - sin x) (f' := fun x => (1 - x^2/2 + x^4/24) - cos x)
    ?_ gap4 (by norm_num) x hx
  intro x
  convert (((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (Real.hasDerivAt_sin x) using 1; ring

private lemma gap6 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
  refine rising (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) (f' := fun x => (x - x^3/6 + x^5/120) - sin x)
    ?_ gap5 (by norm_num) x hx
  intro x
  convert (Real.hasDerivAt_cos x).sub ((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)) using 1; ring

private lemma gap7 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040) := by
  refine rising (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040)) (f' := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720))
    ?_ gap6 (by norm_num) x hx
  intro x
  convert (Real.hasDerivAt_sin x).sub ((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)) using 1; ring

private lemma gap8 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x := by
  refine rising (f := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x) (f' := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040))
    ?_ gap7 (by norm_num) x hx
  intro x
  convert (((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (Real.hasDerivAt_cos x) using 1; ring

private lemma gap9 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x := by
  refine rising (f := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x) (f' := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x)
    ?_ gap8 (by norm_num) x hx
  intro x
  convert (((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (Real.hasDerivAt_sin x) using 1; ring

private lemma gap10 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
  refine rising (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800)) (f' := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x)
    ?_ gap9 (by norm_num) x hx
  intro x
  convert (Real.hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800)) using 1; ring

def cos8 (x : ℝ) := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320
lemma bound8 (x : ℝ) : cos x ≤ cos8 x := by
  have h := sub_nonneg.mp (gap8 |x| (abs_nonneg _))
  rw [cos_abs] at h
  simpa only [cos8, show |x|^2 = x^2 by rw [← abs_pow, abs_of_nonneg (by positivity)], show |x|^4 = x^4 by rw [← abs_pow, abs_of_nonneg (by positivity)], show |x|^6 = x^6 by rw [← abs_pow, abs_of_nonneg (by positivity)], show |x|^8 = x^8 by rw [← abs_pow, abs_of_nonneg (by positivity)]] using h

def cos10 (x : ℝ) := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800
lemma bound10 (x : ℝ) : cos10 x ≤ cos x := by
  have h := sub_nonneg.mp (gap10 |x| (abs_nonneg _))
  rw [cos_abs] at h
  simpa only [cos10, show |x|^2 = x^2 by rw [← abs_pow, abs_of_nonneg (by positivity)], show |x|^4 = x^4 by rw [← abs_pow, abs_of_nonneg (by positivity)], show |x|^6 = x^6 by rw [← abs_pow, abs_of_nonneg (by positivity)], show |x|^8 = x^8 by rw [← abs_pow, abs_of_nonneg (by positivity)], show |x|^10 = x^10 by rw [← abs_pow, abs_of_nonneg (by positivity)]] using h

end
end Halfspace.Two.Test
