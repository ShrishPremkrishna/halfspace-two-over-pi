import Half.MixedSupport

/-! # A trial direction tilted away from a distinguished contrast

On ties, keep the contrast sign, resolved by the remainder where both
levels vanish. Compare with the original sign pointwise there. -/
namespace Halfspace.Two.Tilt
open Real Finset
noncomputable section
variable {n : ℕ} {H D V T : Fin n → ℝ} {R δ α τ r t : ℝ}

def remainder (H D T : Fin n → ℝ) :=
  Ex (fun x => Real.sign (lin H x) * lin T x) +
  Ex (fun x => if lin H x = 0 then Real.sign (lin D x) * lin T x +
    |lin T x| * (if lin D x = 0 then 1 else 0) else 0)

lemma bound (ha : V = α • D + τ • T) (hp : 0 < τ) (ht : 0 ≤ t)
    (ho : r*τ ≤ α*t) (hf : Strict (H+δ • V)) :
    r*G.slope H D + t*remainder H D T ≤ support H V (r • D + t • T) := by
  have h (x : Cube n) (hx : lin H x = 0) :
      α*lin D x + τ*lin T x ≠ 0 := by
    intro h0
    apply hf x
    rw [lin_add,lin_smul,hx,ha,lin_add,lin_smul,lin_smul,h0,mul_zero,zero_add]
  rw [G.slope,remainder,support]
  simp only [← Ex_mul_left,← Ex_add]
  apply Ex_mono
  intro x
  simp only [lin_add,lin_smul]
  by_cases hx : lin H x = 0
  · rw [ite_eq_left hx,ite_eq_left hx,ite_eq_left hx,ha,lin_add,lin_smul,lin_smul]
    linarith only [Y.pair_point ht hp ho (lin D x) (lin T x) (h x hx)]
  · rw [ite_eq_right hx,ite_eq_right hx,ite_eq_right hx]
    exact le_of_eq (by ring)

lemma safe (ha : V = α • D + τ • T) (hp : 0 < τ) (he : α^2+τ^2 = 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hu : r^2+t^2 = 1) (hl : r ≤ α)
    (hs : (r=α ∧ t=τ) ∨ ∀ x, lin H x ≠ 0 → R*|lin D x| ≤ r*|lin H x|) :
    Safe R H V (r • D + t • T) := by
  rcases hs with ⟨rfl,rfl⟩|hs
  · rw [← ha]; exact safe_self _ _ _
  have hb : τ ≤ t := by
    apply le_of_sq_le_sq _ ht
    linarith only [hu,he,pow_le_pow_left₀ hr hl 2]
  have hn := sub_nonneg.mpr (Halfspace.Y.trial_order (hr.trans hl) ht hr he hu hl)
  have hc : α*r+τ*t ≤ 1 := by linarith only [he,hu,sq_nonneg (α-r),sq_nonneg (τ-t)]
  have hd : (α*t-r*τ)*r ≤ t-τ := by
    linarith only [mul_le_mul_of_nonneg_left hc ht,congrArg (fun z => z*τ) hu]
  refine ⟨τ,t,hp,hb,fun x hx => ?_⟩
  have hz : τ*lin (r • D+t • T) x-t*lin V x = -((α*t-r*τ)*lin D x) := by
    rw [ha,lin_add,lin_add,lin_smul,lin_smul,lin_smul,lin_smul]; ring
  rw [hz,abs_neg,abs_mul,abs_of_nonneg hn,mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (hs x hx) hn)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

lemma split (hv : dot V V = 1) (ho : dot H V = 0)
    (hd : dot D D = 1) (he : dot H D = 0)
    (hz : ∃ x, lin H x = 0 ∧ lin D x = 0) (hf : Strict (H+δ • V)) :
    ∃ (τ : ℝ) (T : Fin n → ℝ), 0 < τ ∧ dot T T = 1 ∧ dot D T = 0 ∧ dot H T = 0 ∧
      V = dot V D • D + τ • T ∧ (dot V D)^2 + τ^2 = 1 := by
  let z := V - dot V D • D
  have hn : z ≠ 0 := by
    intro h
    obtain ⟨x,hx,hy⟩ := hz
    apply hf x
    rw [lin_add,lin_smul,show V = dot V D • D from sub_eq_zero.mp h,lin_smul,hx,hy]
    ring
  have hτ := hat_pos hn
  refine ⟨_,hat z,hτ,hat_self hn,?_,?_,?_,?_⟩
  · suffices dot z D = 0 by rw [dot_comm,hat_dot,this,mul_zero]
    unfold z
    rw [dot_sub_left,dot_smul_left,hd,mul_one,sub_self]
  · suffices dot H z = 0 by rw [dot_comm,hat_dot,dot_comm z H,this,mul_zero]
    unfold z
    rw [dot_sub_right,dot_smul_right,ho,he,mul_zero,sub_self]
  · rw [hat,smul_smul,mul_inv_cancel₀ hτ.ne',one_smul]
    unfold z; abel
  · rw [sq_sqrt (dot_self_nonneg _)]
    unfold z
    rw [dot_sub_self,dot_smul_right,dot_smul_left,dot_smul_right,hd,hv]
    ring

lemma test {μ Y : ℝ} (hδ : 0 < δ) (hd : δ ≤ R) (hr : R ≤ μ)
    (hf : Strict (H+δ • V)) (hs : √((dot H H+μ^2)*(2/π)) < F H+μ*Y)
    {Z : Fin n → ℝ} (hsafe : Safe R H V Z) (ho : dot H Z = 0)
    (hu : dot Z Z = 1) (hy : Y ≤ support H V Z) : 2/π < W (H+δ • V) := by
  have hx := switch_test hδ hd hr hf hsafe ho hu
  by_contra! hbad
  exact hs.not_ge ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hy
    ((hδ.le.trans hd).trans hr))).trans (hx.trans (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hbad (add_nonneg (dot_self_nonneg _) (sq_nonneg _))))))

/-- Clip the cosine at .85. Below the starting point l one may instead
use any radial estimate. The two inequalities for Y are endpoint tests. -/
theorem oriented {μ Y A B l b : ℝ} (hδ : 0 < δ) (hd : δ ≤ R) (hr : R ≤ μ)
    (hf : Strict (H+δ • V)) (hs : √((dot H H+μ^2)*(2/π)) < F H+μ*Y)
    (hv : dot V V = 1) (ho : dot H V = 0)
    (hd' : dot D D = 1) (he : dot H D = 0) (ha : 0 ≤ dot V D)
    (hz : ∃ x, lin H x = 0 ∧ lin D x = 0)
    (hl : ∀ x, lin H x ≠ 0 → R*|lin D x| ≤ 0.85*|lin H x|)
    (hA : A ≤ G.slope H D)
    (hB : ∀ T, dot T T = 1 → dot H T = 0 → dot D T = 0 → B ≤ remainder H D T)
    (hb : 0 ≤ B) (hu : l^2+b^2 = 1) (h1 : Y ≤ l*A+b*B)
    (h2 : Y ≤ 0.85*A+0.5267*B)
    (hsmall : dot V D < l → Y ≤ G.slope H V) : 2/π < W (H+δ • V) := by
  rcases lt_or_ge (dot V D) l with ht|ht
  · apply test hδ hd hr hf hs (safe_self _ _ _) ho hv
    refine (hsmall ht).trans_eq ?_
    rw [G.slope,support]
    refine congrArg (fun z => _+z) (Ex_congr fun x => ?_)
    split_ifs <;> simp [sign_mul_self']
  obtain ⟨τ,T,hτ,hT,hDT,hHT,hV,hn⟩ := split hv ho hd' he hz hf
  have hb' := hB T hT hHT hDT
  have hg : 0.85^2+(√(1-0.85^2))^2 = (1:ℝ) := by rw [sq_sqrt (by norm_num)]; ring
  have h2' : Y ≤ 0.85*A+√(1-0.85^2)*B := h2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by norm_num)) hb))
  rcases lt_or_ge (dot V D) 0.85 with hc|hc
  · apply test hδ hd hr hf hs (safe_self _ _ _) ho hv
    have hy := Halfspace.Y.arc_lower hτ.le hn hu hg ht hc hb h1 h2'
    have hx := bound hV hτ hτ.le le_rfl hf
    rw [← hV] at hx
    exact hy.trans ((add_le_add (mul_le_mul_of_nonneg_left hA ha)
      (mul_le_mul_of_nonneg_left hb' hτ.le)).trans hx)
  · have hk := sqrt_nonneg (1-0.85^2)
    apply test hδ hd hr hf hs (safe hV hτ hn (by norm_num) hk hg hc (Or.inr hl))
    · rw [dot_add_right,dot_smul_right,dot_smul_right,he,hHT]; ring
    · rw [dot_add_self,dot_smul_left,dot_smul_right,dot_smul_right,
        dot_smul_left,dot_smul_right,dot_smul_left,hd',hDT,hT]
      linarith only [hg]
    · exact h2'.trans ((add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
        (mul_le_mul_of_nonneg_left hb' hk)).trans
          (bound hV hτ hk (Halfspace.Y.trial_order ha hk (by norm_num) hn hg hc) hf))

end
end Halfspace.Two.Tilt
