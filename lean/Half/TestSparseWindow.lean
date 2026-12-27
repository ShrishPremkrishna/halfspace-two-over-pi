import Half.TestSparsePick

/-! # Split a shift once, using both signs at the reflected endpoint -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n j : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {S : Finset (Fin n)}
  {a c u z w r A B l y f g L U : ℝ}

lemma part_triangle (b v : Fin n → ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : ∑ i ∈ S, b i^2 ≤ A^2) (hy : ∑ i ∈ S, v i^2 ≤ B^2) :
    ∑ i ∈ S, (b i-v i)^2 ≤ (A+B)^2 := by
  have he := sum_mul_sq_le_sq_mul_sq S b v
  have hh : -(∑ i ∈ S, b i*v i) ≤ A*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq,mul_pow]
    exact he.trans (mul_le_mul hx hy (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
  linarith only [hh,hx,hy]

lemma part_shift (b v : Fin n → ℝ) (_ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : A^2 ≤ partDist S b) (hy : ∑ i ∈ S, v i^2 ≤ B^2) :
    (max 0 (A-B))^2 ≤ partDist S (b+v) := by
  let d := partDist S (b+v)
  let m := nearest (b+v)
  let t := b+v-π • vec m
  have he : ∑ i ∈ S, t i^2 = d := by
    unfold d partDist
    apply sum_congr rfl
    intro i _
    rw [dpi,sq_abs]
    rfl
  have hp : 0 ≤ d := by rw [← he]; exact sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : partDist S b ≤ ∑ i ∈ S, (t i-v i)^2 := by
    apply sum_le_sum
    intro i _
    have hm : t i-v i = b i-π*m i := by simp [t,vec]; ring
    rw [hm,← sq_abs (b i-π*m i)]
    exact pow_le_pow_left₀ (dpi_nonneg _) (dpi_closest _ _) 2
  have h₂ := part_triangle t v (sqrt_nonneg d) hb (he.le.trans (sq_sqrt hp).ge) hy
  have h₃ := le_of_sq_le_sq (hx.trans (h₁.trans h₂)) (by positivity)
  have h₄ : max 0 (A-B) ≤ √d := max_le (sqrt_nonneg _) (by linarith)
  exact (pow_le_pow_left₀ (le_max_left _ _) h₄ 2).trans_eq (sq_sqrt hp)

lemma part_product {b : Fin n → ℝ} (h : A^2 ≤ partDist S b) :
    |∏ i ∈ S, cos (b i)| ≤ bell A :=
  (partial_gaussian b (fun i => dpi (b i)^2) S (fun _ => abs_cos_le _)).trans
    (exp_le_exp.mpr (by unfold partDist at h; linarith only [h]))

lemma shift_symmetry (hd : 0 < mass k) (t : ℝ) :
    window (unitBlock k) v z (√(mass k)*t) =
    (phi (t • vec k+z • v)+phi (t • vec k+ -(z • v)))/2 := by
  have hx : (√(mass k)*t) • unitBlock k = t • vec k := by
    change _ • ((√(mass k))⁻¹ • vec k) = _
    rw [smul_smul,mul_comm _ t,mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr hd).ne',mul_one]
  have hneg (u : Fin n → ℝ) : phi (-u) = phi u := by simp [phi]
  unfold window wave
  rw [neg_smul,hx,show -(t • vec k)+z • v = -(t • vec k+ -(z • v)) by abel,hneg]

namespace Pick
variable (h : Pick k j a c)
include h

lemma cos_selected (v : Fin n → ℝ) (u : ℝ)
    (hs : SineCap j U f) (hb : ∑ i ∈ h.S, (u*vec k i-v i)^2 ≤ U) :
    |∏ i ∈ h.S, cos (π/2*vec k i-(u*vec k i-v i))| ≤ f :=
  hs.odd h.size h.odd (fun i => u*vec k i-v i) hb

lemma cos_rest (hc : 0 ≤ c) (hu : 0 ≤ u) (ht : u ≤ π/12)
    (hr : 0 ≤ r) (hv : ∑ i ∈ h.Sᶜ, v i^2 ≤ r^2) :
    |∏ i ∈ h.Sᶜ, cos ((((π/2-u) • vec k)+v) i)| ≤ bell (max 0 (c*(√(mass k)*u)-r)) := by
  have hp : 0 ≤ mass k := dot_self_nonneg _
  have he : (c*(√(mass k)*u))^2 ≤ partDist h.Sᶜ ((π/2-u) • vec k) := by
    rw [mul_pow,mul_pow,sq_sqrt hp,← mul_assoc]
    exact h.floor u hu ht
  exact part_product (part_shift _ _ (by positivity) hr he hv)

lemma product (hc : 0 ≤ c) (hu : 0 ≤ u) (ht : u ≤ π/12)
    (hr : 0 ≤ r) (hv : ∑ i ∈ h.Sᶜ, v i^2 ≤ r^2)
    (hs : SineCap j U f) (hb : ∑ i ∈ h.S, (u*vec k i-v i)^2 ≤ U) :
    |phi ((π/2-u) • vec k+v)| ≤ f*bell (max 0 (c*(√(mass k)*u)-r)) := by
  have he (i : Fin n) : (((π/2-u) • vec k)+v) i = π/2*vec k i-(u*vec k i-v i) := by
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  have ho : |∏ i ∈ h.S, cos ((((π/2-u) • vec k)+v) i)| ≤ f := by
    simp only [he]
    exact h.cos_selected v u hs hb
  rw [phi,← prod_mul_prod_compl h.S,abs_mul]
  exact mul_le_mul ho (h.cos_rest hc hu ht hr hv) (abs_nonneg _) hs.2.1

lemma shift (hd : 0 < mass k) (ha : 0 ≤ a) (hc : 0 ≤ c) (hu : 0 ≤ u) (ht : u ≤ π/12)
    (hr : 0 ≤ r) (hw : 0 ≤ w)
    (h₁ : ∑ i ∈ h.S, (z*v i)^2 ≤ w^2) (h₂ : ∑ i ∈ h.Sᶜ, (z*v i)^2 ≤ r^2)
    (hs : SineCap j U f) (hs' : SineCap j L g)
    (h₃ : (a*(√(mass k)*u)+w)^2 ≤ U) (h₄ : (a*(√(mass k)*u))^2+w^2 ≤ L) :
    window (unitBlock k) v z (√(mass k)*(π/2-u)) ≤
      (f+g)/2*bell (max 0 (c*(√(mass k)*u)-r)) := by
  have hx : ∑ i ∈ h.S, (u*vec k i)^2 ≤ (a*(√(mass k)*u))^2 := by
    simp only [mul_pow,← mul_sum,sq_sqrt hd.le]
    linarith only [mul_le_mul_of_nonneg_left h.energy (sq_nonneg u)]
  have hn : 0 ≤ a*(√(mass k)*u) := by positivity
  have hy : ∑ i ∈ h.S, ((z • v) i)^2 ≤ w^2 := h₁
  have hy' : ∑ i ∈ h.S, ((-(z • v)) i)^2 ≤ w^2 := by simpa using hy
  have hz : ∑ i ∈ h.Sᶜ, ((z • v) i)^2 ≤ r^2 := h₂
  have hz' : ∑ i ∈ h.Sᶜ, ((-(z • v)) i)^2 ≤ r^2 := by simpa using hz
  have hpos := h.product hc hu ht hr hz hs ((part_triangle (fun i => u*vec k i) _
    hn hw hx hy).trans h₃)
  have hneg := h.product hc hu ht hr hz' hs ((part_triangle (fun i => u*vec k i) _
    hn hw hx hy').trans h₃)
  have hsum : (∑ i ∈ h.S, (u*vec k i-(z • v) i)^2) +
      (∑ i ∈ h.S, (u*vec k i-(-(z • v)) i)^2) ≤ 2*L := by
    simp only [Pi.neg_apply,sub_neg_eq_add,sub_sq,add_sq,sum_add_distrib,sum_sub_distrib]
    linarith only [hx,hy,h₄]
  rw [shift_symmetry hd]
  rcases le_total (∑ i ∈ h.S, (u*vec k i-(z • v) i)^2) L with hh|hh
  · have hm := h.product hc hu ht hr hz hs' hh
    linarith only [(le_abs_self _).trans hm,(le_abs_self _).trans hneg]
  have hm := h.product hc hu ht hr hz' hs' (by linarith only [hsum,hh])
  linarith only [(le_abs_self _).trans hpos,(le_abs_self _).trans hm]

end Pick
end
end Halfspace.Two.Test
