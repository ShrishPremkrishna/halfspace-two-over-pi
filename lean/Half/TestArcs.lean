import Half.TestTailTable

/-! # Joining the three arcs of the covariance integral -/
namespace Halfspace.Two.Test
open Real Finset intervalIntegral
noncomputable section
variable {n : ℕ} {b v : Fin n → ℝ} {a d s R m X e : ℝ}

lemma lower_arc {f : ℝ → ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 ≤ R)
    (hf : Continuous f) (h : ∀ x ∈ Set.Icc 0 a, f x ≤ bell x * (7/15*s*R*x^6)) :
    (∫ x in (0:ℝ)..a, f x) ≤ 7*s*R*area := by
  have hi : Continuous fun x => 7/15*s*R*(x^6*bell x) := by fun_prop
  refine (integral_mono_on ha (hf.intervalIntegrable _ _) (hi.intervalIntegrable _ _)
    (fun x hx => (h x hx).trans_eq (by ring))).trans ?_
  rw [integral_const_mul]
  change 7/15*s*R*truncated a 6 ≤ _
  linarith only [mul_le_mul_of_nonneg_left (moments ha).2.2 (show 0 ≤ s*R by positivity)]

lemma upper_arc {f : ℝ → ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hf : Continuous f) (h : ∀ x ∈ Set.Icc 0 a,
      f x ≤ bell x * (1+s*x^2+5.5/3*s^2*x^4)) :
    (∫ x in (0:ℝ)..a, f x) ≤ (1+s+5.5*s^2)*area := by
  have h₀ : Continuous fun x => x^(0:ℕ)*bell x := by fun_prop
  have h₂ : Continuous fun x => s*(x^2*bell x) := by fun_prop
  have h₄ : Continuous fun x => 5.5/3*s^2*(x^4*bell x) := by fun_prop
  have h₀₂ : Continuous fun x => x^(0:ℕ)*bell x+s*(x^2*bell x) := h₀.add h₂
  have htot : Continuous fun x => x^(0:ℕ)*bell x+s*(x^2*bell x)+5.5/3*s^2*(x^4*bell x) := h₀₂.add h₄
  refine (integral_mono_on ha (hf.intervalIntegrable _ _)
    (htot.intervalIntegrable _ _) (fun x hx =>
      (h x hx).trans_eq (by ring))).trans ?_
  rw [integral_add (h₀₂.intervalIntegrable _ _) (h₄.intervalIntegrable _ _),
    integral_add (h₀.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    integral_const_mul,integral_const_mul]
  change truncated a 0 + s*truncated a 2 + 5.5/3*s^2*truncated a 4 ≤ _
  linarith only [truncated_zero ha,mul_le_mul_of_nonneg_left (moments ha).1 hs,
    mul_le_mul_of_nonneg_left (moments ha).2.1 (sq_nonneg s)]

structure Cuts (s X e : ℝ) where
  cap : ℝ
  a : ℝ
  d : ℝ
  le : s ≤ cap
  pos : 0 < a
  order : a ≤ d
  stop : d ≤ X
  small : cap*a^2 ≤ 1.10^2
  medium : cap*d^2 ≤ 1.77^2
  good : 0 < 1-2*cap
  budget : tail (1-2*cap) a + tail 0.5076 d ≤ e*area

def allowance (s : ℝ) := if s ≤ 0.073 then (0.006:ℝ) else if s ≤ 0.08001 then 0.009 else 0.039

def cuts (hs : s ≤ 0.1) (hx : 6.551 ≤ X) : Cuts s X (allowance s) := by
  unfold allowance
  split
  · exact ⟨0.073,4.071,6.551,‹_›,by norm_num,by norm_num,hx,
      by norm_num,by norm_num,by norm_num,small_tail⟩
  split
  · exact ⟨0.08001,3.888,6.257,‹_›,by norm_num,by norm_num,by linarith,
      by norm_num,by norm_num,by norm_num,medium_tail⟩
  exact ⟨0.1,3.478,5.597,hs,by norm_num,by norm_num,by linarith,
    by norm_num,by norm_num,by norm_num,by simpa only [show (0.10:ℝ) = 0.1 by norm_num] using large_tail⟩

lemma Cuts.combine (t : Cuts s X e) {f : ℝ → ℝ} {B : ℝ}
    (hf : Continuous f) (hi : (∫ x in (0:ℝ)..t.a, f x) ≤ B*area)
    (hm : ∀ x ∈ Set.Icc t.a t.d, f x ≤ cost (1-2*t.cap) x)
    (ho : ∀ x ∈ Set.Icc t.d X, f x ≤ cost 0.5076 x) :
    (∫ x in (0:ℝ)..X, f x) ≤ (B+e)*area := by
  have h := tail_bound t.good t.pos t.order hf hm
  have h' := tail_bound (by norm_num : (0:ℝ) < 0.5076) (t.pos.trans_le t.order) t.stop hf ho
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 t.d)
    (hf.intervalIntegrable t.d X), ← integral_add_adjacent_intervals (hf.intervalIntegrable 0 t.a)
    (hf.intervalIntegrable t.a t.d)]
  linarith only [hi,h,h',t.budget]

end
end Halfspace.Two.Test
