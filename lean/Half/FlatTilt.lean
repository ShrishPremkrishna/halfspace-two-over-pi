import Half.FlatTest
import Half.YbProject

/-! # Projecting on the slice while controlling off-slice switches -/
namespace Halfspace.Y
open Real Finset
noncomputable section
variable {n q : ℕ} {a c u : Fin n → ℝ} {b d v : Fin q → ℝ}
variable {μ L A B α τ r t R T : ℝ}

def Limited (c : Fin n → ℝ) (d : Fin q → ℝ) (L r : ℝ) : Prop :=
  ∀ x y, level x ≠ 0 → 0.714 * |full c d x y| ≤ r*L*|level x|

lemma admissible_tilt (hl : 0 < L) (hτ : 0 < τ) (he : (α*L)^2 + τ^2 = 1)
    (ha : a = α • c + τ • u) (hb : b = α • d + τ • v)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r^2+t^2 = 1) (hp : r ≤ α*L)
    (hs : (r = α*L ∧ t = τ) ∨ Limited c d L r) :
    Admissible a b ((r/L) • c + t • u) ((r/L) • d + t • v) := by
  rcases hs with ⟨rfl,rfl⟩ | hs
  · rw [mul_div_cancel_right₀ _ hl.ne', ← ha, ← hb]
    exact ⟨1,1,one_pos,le_rfl,fun _ _ _ => by simp⟩
  have hle : τ ≤ t := by
    apply le_of_sq_le_sq _ ht
    linarith [pow_le_pow_left₀ hr hp 2]
  have hn : 0 ≤ α*L*t-r*τ :=
    sub_nonneg.mpr (trial_order (hr.trans hp) ht hr he hrt hp)
  have hcs : α*L*r+τ*t ≤ 1 := by
    linarith [sq_nonneg (α*L-r), sq_nonneg (τ-t)]
  have hdiff : (α*L*t-r*τ)*r ≤ t-τ := by
    linarith only [mul_le_mul_of_nonneg_left hcs ht, congrArg (fun z => z*τ) hrt]
  refine ⟨τ,t,hτ,hle,fun x y hx => ?_⟩
  have eq : τ * full ((r/L) • c + t • u) ((r/L) • d + t • v) x y - t * full a b x y =
      -((α*L*t-r*τ)/L * full c d x y) := by
    rw [ha,hb]
    simp only [full,lin_add,lin_smul]
    field_simp
    ring
  rw [eq,abs_neg,abs_mul,abs_of_nonneg (div_nonneg hn hl.le),mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (hs x y hx) (div_nonneg hn hl.le))
  rw [← mul_assoc, show (α*L*t-r*τ)/L*(r*L) = (α*L*t-r*τ)*r by field_simp]
  exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)

lemma Deficit.tilt (h : Deficit a b μ) (p : PairData c d L A B)
    (hτ : 0 < τ) (hu : ∑ i, u i = 0) (hv : dot u u + dot v v = 1)
    (ho : dot u c + dot v d = 0) (he : (α*L)^2 + τ^2 = 1)
    (ha : a = α • c + τ • u) (hb : b = α • d + τ • v)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r^2+t^2 = 1) (hp : r ≤ α*L)
    (hs : (r = α*L ∧ t = τ) ∨ Limited c d L r) : r*A+t*B < μ := by
  have hl := p.pos
  have hc : r/L*τ ≤ α*t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl]
    linarith [trial_order (hr.trans hp) ht hr he hrt hp]
  let w := (r/L) • c + t • u
  let z := (r/L) • d + t • v
  have hw : dot w w + dot z z = 1 := by
    have hh : (r/L)^2*L^2 = r^2 := by field_simp
    simp only [w,z,dot_add_self,dot_smul_left,dot_smul_right,dot_comm c u,dot_comm d v]
    linarith [congrArg (fun x => (r/L)^2*x) p.norm, congrArg (fun x => t^2*x) hv,
      congrArg (fun x => 2*(r/L)*t*x) ho]
  have hform (x y) : form a b x y = α*form c d x y + τ*form u v x y := by
    rw [ha,hb]
    simp only [form,lin_add,lin_smul]
    ring
  refine lt_of_le_of_lt ?_ (h.low w z (by simp [w,sum_add_distrib,← mul_sum,p.center,hu])
    hw (admissible_tilt hl hτ he ha hb hr ht hrt hp hs))
  have hi (x : Slice n) (y : Cube q) :=
    pair_point ht hτ hc (form c d x y) (form u v x y) (by rw [← hform]; exact h.free _ _)
  have hm := E_mono hi
  rw [E_add, E_mul_left, E_mul_left] at hm
  have hh := add_le_add (mul_le_mul_of_nonneg_left p.first (div_nonneg hr hl.le))
    (mul_le_mul_of_nonneg_left (p.residual u v hu hv ho) ht)
  rw [show r/L*(L*A) = r*A by field_simp] at hh
  refine (hh.trans hm).trans (le_of_eq (E_congr fun x y => ?_))
  rw [hform]; congr 1
  simp only [form, w,z,lin_add,lin_smul]; ring

/-- A linear functional with nonnegative second coefficient stays above
its endpoint minimum on an arc of the upper unit semicircle. -/
lemma arc_lower {x y : ℝ} (hy : 0 ≤ y) (hxy : x^2+y^2 = 1)
    (hrt : r^2+t^2 = 1) (hRT : R^2+T^2 = 1)
    (hx : r ≤ x) (hx' : x < R) (hb : 0 ≤ B)
    (h₁ : μ ≤ r*A+t*B) (h₂ : μ ≤ R*A+T*B) : μ ≤ x*A+y*B := by
  have h : 0 < R-r := sub_pos.mpr (hx.trans_lt hx')
  have hp := sub_nonneg.mpr hx
  have hq := sub_nonneg.mpr hx'.le
  have he : (R-x)*t + (x-r)*T ≤ (R-r)*y := by
    apply le_of_sq_le_sq _ (mul_nonneg h.le hy)
    have h0 := mul_nonneg (mul_nonneg hp hq) (add_nonneg (sq_nonneg (R-r)) (sq_nonneg (t-T)))
    linarith only [h0, congrArg (fun z => (R-r)^2*z) hxy,
      congrArg (fun z => (R-r)*(R-x)*z) hrt, congrArg (fun z => (R-r)*(x-r)*z) hRT]
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_right he hb, mul_le_mul_of_nonneg_left h₁ hq,
    mul_le_mul_of_nonneg_left h₂ hp]

lemma Deficit.exclude_pos (h : Deficit a b μ) (p : PairData c d L A B)
    (hn : 4 ≤ n) (he : Even n) (hr : 0 ≤ r) (hrt : r^2+t^2 = 1)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hRT : R^2+T^2 = 1) (hb : 0 ≤ B)
    (h₁ : μ ≤ r*A+t*B) (h₂ : μ ≤ R*A+T*B) (hs : Limited c d L R) :
    dot a c + dot b d < r*L := by
  by_contra! hp
  obtain ⟨u,v,α,τ,hτ,hu,hv,ho,hα,hunit,ha,hd⟩ :=
    pair_decomp p hn he h.center h.unit h.free
  have hle : r ≤ α*L := le_of_mul_le_mul_right (by linarith) p.pos
  rcases le_or_gt R (α*L) with h' | h'
  · exact h₂.not_gt (h.tilt p hτ hu hv ho hunit ha hd hR hT hRT h' (.inr hs))
  · exact (arc_lower hτ.le hunit hrt hRT hle h' hb h₁ h₂).not_gt
      (h.tilt p hτ hu hv ho hunit ha hd (hr.trans hle) hτ.le hunit le_rfl (.inl ⟨rfl,rfl⟩))

lemma Deficit.exclude (h : Deficit a b μ) (p : PairData c d L A B)
    (hn : 4 ≤ n) (he : Even n) (hr : 0 ≤ r) (hrt : r^2+t^2 = 1)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hRT : R^2+T^2 = 1) (hb : 0 ≤ B)
    (h₁ : μ ≤ r*A+t*B) (h₂ : μ ≤ R*A+T*B) (hs : Limited c d L R) :
    |dot a c + dot b d| < r*L := by
  have h' := h.neg.exclude_pos p hn he hr hrt hR hT hRT hb h₁ h₂ hs
  rw [dot_smul_left, dot_smul_left] at h'
  exact abs_lt.mpr ⟨by linarith, h.exclude_pos p hn he hr hrt hR hT hRT hb h₁ h₂ hs⟩

end
end Halfspace.Y
