import Half.YcRadius
import Half.YcTrials
import Half.FlatPairs

/-! # Keeping one free sign and bounding the other signs by their norm -/

namespace Halfspace.Y
open Real Finset
noncomputable section

variable {n q M A H R : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ} {e L : ℝ}

private lemma reverse_mem (he : Even n) (x : Slice n) :
    #{i | neg x.val i = true} = n/2 := by
  have h := lin_one (neg x.val)
  rw [lin_neg, show lin (fun _ => 1) x.val = 0 by simpa [lin] using slice_sum he x] at h
  have h' : 2 * ((n/2 : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' he.two_dvd
  exact_mod_cast (show (#{i | neg x.val i = true} : ℝ) = ↑(n/2 : ℕ) by linarith)

def reverseSlice (he : Even n) : Equiv.Perm (Slice n) where
  toFun x := ⟨neg x.val, reverse_mem he x⟩
  invFun x := ⟨neg x.val, reverse_mem he x⟩
  left_inv x := Subtype.ext (by simp [neg])
  right_inv x := Subtype.ext (by simp [neg])

def clipped (a : Fin n → ℝ) (w r : ℝ) :=
  sm (fun x => max |lin a x.val + w| (0.7071*r))

lemma clipped_neg (he : Even n) (a : Fin n → ℝ) (w r : ℝ) :
    clipped a (-w) r = clipped a w r := by
  unfold clipped
  rw [← sm_equiv (reverseSlice he) (fun x => max |lin a x.val + w| (0.7071*r))]
  simp only [reverseSlice, Equiv.coe_fn_mk, lin_neg, show ∀ t : ℝ, -t+w = -(t + -w) by
    intro t; ring, abs_neg]

lemma clipped_le (a : Fin n → ℝ) (b : Fin q → ℝ) (w : ℝ) :
    clipped a w √(dot b b) ≤ E (fun x y => |lin a x.val + w + lin b y|) := by
  rw [E_sm]
  apply sm_mono
  intro x
  rw [free_shift]
  apply max_le
  · exact (Ex_const _).symm.le.trans (Ex_mono fun _ => le_max_left _ _)
  have h₂ : 0.7071 ≤ 1/√2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
  refine le_trans ?_ ((szarek b).trans (Ex_mono fun _ => le_max_right _ _))
  rw [div_eq_inv_mul, ← one_div]
  exact mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _)

lemma clipped_one (he : Even n) (a : Fin n → ℝ) (b : Fin q → ℝ) (j : Fin q) :
    let u := b - Pi.single j (b j)
    clipped a |b j| √(dot u u) ≤ E (fun x y => |form a b x y|) := by
  intro u
  have hp := clipped_le a u (b j)
  have hm := clipped_le a u (-b j)
  rw [clipped_neg he] at hm
  have hh (x : Slice n) (y : Cube q) :
      |lin a x.val + b j + lin u y| + |lin a x.val + -b j + lin u y| =
      |form a b x y| + |form a b x (fl j y)| := by
    simp only [form, u, lin_sub, lin_at, lin_fl]
    rcases sign_options (y j) with h | h <;> rw [h] <;> ring_nf
  have h := E_congr hh
  rw [E_add, E_add, E_free_equiv (fl j) (fun x y => |form a b x y|)] at h
  rcases le_total 0 (b j) with hj | hj
  · rw [abs_of_nonneg hj]; linarith
  rw [abs_of_nonpos hj, clipped_neg he]; linarith

lemma free_single (a : Fin n → ℝ) (b : Fin q → ℝ) (j : Fin q) :
    |b j| ≤ E (fun x y => |form a b x y|) := by
  rw [E_sm, ← sm_const (n := n) |b j|]
  apply sm_mono
  intro x
  simp only [form, free_shift]
  exact (abs_le_first b j).trans (Ex_mono fun _ => le_max_right _ _)

lemma slice_single (hn : 6 ≤ n) (he : Even n) (ha : ∑ i, a i = 0) (b : Fin q → ℝ)
    (i : Fin n) : |a i| ≤ E (fun x y => |form a b x y|) := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have h : |sm (fun x => lin a x.val * sg (x.val i))| ≤ sm (fun x => |lin a x.val|) := by
    simp only [sm, E, Ex_const, abs_div, abs_of_pos (slice_pos n)]
    apply div_le_div_of_nonneg_right _ (slice_pos n).le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [abs_mul, abs_sg]
  rw [slice_mix he ha, abs_div, abs_of_pos hp, abs_mul, Nat.abs_cast] at h
  have hh : |a i| ≤ n * |a i| / ((n:ℝ)-1) := by
    rw [le_div_iff₀ hp]; linarith [abs_nonneg (a i)]
  rw [E_sm]
  refine (hh.trans h).trans (sm_mono fun x => ?_)
  simp only [form, free_shift]
  exact (Ex_const _).symm.le.trans (Ex_mono fun _ => le_max_left _ _)

structure Retained (a : Fin n → ℝ) (b : Fin q → ℝ) (H R : ℕ) (w r : ℝ) : Prop where
  w0 : 0 ≤ w
  r0 : 0 ≤ r
  square : w^2+r^2 = dot b b
  rest : r ≤ (R:ℝ)/1000
  single : w ≤ 0.721
  mixed : ∀ i, |a i| + w ≤ H/1000
  mean : clipped a w r ≤ E (fun x y => |form a b x y|)

lemma SmallCase.mean_le (c : SmallCase n M A H R e L) : (M:ℝ)/100000 ≤ 0.721 := by
  cases c <;> norm_num

lemma SmallCase.free_bound (c : SmallCase n M A H R e L) (h : Deficit a b (M/100000))
    (i j : Fin q) (hij : i ≠ j) : |b i| + |b j| < 0.911 := by
  obtain ⟨s,hs,hs'⟩ := pick_sign (b i)
  obtain ⟨t,ht,ht'⟩ := pick_sign (b j)
  obtain ⟨hn,he⟩ := c.size
  have hA : 0.70 ≤ 1/√2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hB : 0.245 ≤ m0 n/2 := by
    cases c <;> rw [le_div_iff₀ (by norm_num)] <;> apply le_sqrt_of_sq_le <;> norm_num
  have hx := h.clipped (free_data (by omega) he hij hs ht) hn he c.free_trial hA hB
    (by norm_num) (by linarith [c.mean_le]) (limited_free he hs ht (by norm_num))
  rw [dot_zero_right,zero_add,dot_add_right,dot_at,dot_at,hs',ht'] at hx
  exact lt_of_le_of_lt (le_abs_self _) hx

lemma SmallCase.mixed_bound (c : SmallCase n M A H R e L) (h : Deficit a b (M/100000))
    (i : Fin n) (j : Fin q) : |a i| + |b j| < H/1000 := by
  obtain ⟨s,hs,hs'⟩ := pick_sign (a i)
  obtain ⟨t,ht,ht'⟩ := pick_sign (b j)
  obtain ⟨hn,he⟩ := c.size
  have hA : 0.70 ≤ 1/√(2-1/(n:ℝ)) := by
    have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < 2-1/(n:ℝ) := by rw [sub_pos,div_lt_iff₀ (by positivity)]; linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt hp.le, show 0 ≤ 1/(n:ℝ) by positivity]
  have hB : 0.245 ≤ m0 n/2-1/(2*(n-1)) := by
    rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
    apply le_sqrt_of_sq_le
    cases c <;> norm_num
  have hx := h.clipped (mixed_data hn he i j hs ht) hn he c.mixed_trial hA hB
    (by norm_num) (by linarith [c.mean_le]) (limited_mixed hn he hs ht (by norm_num))
  rw [unitC_dot h.center,dot_at,hs',ht'] at hx
  exact lt_of_le_of_lt (le_abs_self _) hx

lemma SmallCase.same_bound (c : SmallCase n M A H R e L) (h : Deficit a b (M/100000))
    (i j : Fin n) (hij : i ≠ j) : |a i + a j| < A/1000 := by
  obtain ⟨hn,he⟩ := c.size
  have hA : 0.69 ≤ m0 n := by
    apply le_sqrt_of_sq_le
    cases c <;> norm_num
  have hB : 0.30 ≤ n*m0 (n-2)/(2*(n-1)) := by
    have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
    have ht : 0.6 ≤ m0 (n-2) := by apply le_sqrt_of_sq_le; cases c <;> norm_num
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]
  have hx := h.clipped (same_data hn he hij) hn he c.same_trial hA hB
    (by norm_num) (by linarith [c.mean_le]) (limited_same hn he (by norm_num))
  simpa only [dot_zero_right,add_zero,dot_add_right,unitC_dot h.center,mul_one] using hx

lemma SmallCase.retain (c : SmallCase n M A H R e L) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1) (hw : Deficit a b (M/100000)) :
    ∃ w r : ℝ, Retained a b H R w r := by
  obtain ⟨hn,he⟩ := c.size
  have hm := hw.mean
  have hm' : E (fun x y => |form a b x y|) ≤ 0.721 ∧
      E (fun x y => |form a b x y|) ≤ H/1000 := by
    constructor <;> refine hm.le.trans ?_ <;> cases c <;> norm_num
  have hp (i j : Fin q) (hij : i ≠ j) : |b i| + |b j| < 0.911 :=
    c.free_bound hw i j hij
  let d := scale n (dot a a)
  obtain ⟨hd,hd'⟩ := scale_limits (by omega) hv
  obtain ⟨hl, hl', _, hr, _⟩ := c.radii
  obtain ⟨l,hh⟩ := lattice_error (scale_pos (by omega) (dot_self_nonneg a)) hl
    (c.distance ((c.phase ha hv hw).trans (phase_upper _ _ _)))
  have hu := at_most_one hd hl hl' hp hh
  have hs (u : Fin q → ℝ) (h : ∀ i, u i = 0 ∨ u i = b i ∧ l i = 0) :
      √(dot u u) ≤ (R:ℝ)/1000 := by
    rw [sqrt_le_left (by positivity), dot_self_eq]
    refine le_trans ?_ (hh.le.trans ((mul_le_mul_of_nonneg_right hd' (sq_nonneg L)).trans hr))
    apply sum_le_sum
    intro i _
    rcases h i with h | ⟨h,h'⟩
    · rw [h, zero_pow (by decide)]; exact sq_nonneg _
    simp [h,h']
  by_cases h : ∃ j, l j ≠ 0
  · obtain ⟨j,hj⟩ := h
    let u := b - Pi.single j (b j)
    refine ⟨|b j|, √(dot u u), abs_nonneg _, sqrt_nonneg _, ?_, hs u ?_,
      (free_single a b j).trans hm'.1, fun i => ?_, clipped_one he a b j⟩
    · rw [sq_abs, sq_sqrt (dot_self_nonneg _), show dot u u = _ from erase_sq b j]; ring
    · intro i
      by_cases hij : i = j
      · left; simp [u,hij]
      right; exact ⟨by simp [u,hij], by_contra fun hi => hij (hu i j hi hj)⟩
    exact (c.mixed_bound hw i j).le
  push Not at h
  refine ⟨0, √(dot b b), le_rfl, sqrt_nonneg _, by simp [sq_sqrt (dot_self_nonneg _)],
    hs b (fun i => Or.inr ⟨rfl,h i⟩), by norm_num, fun i => ?_, ?_⟩
  · rw [add_zero]; exact (slice_single hn he ha b i).trans hm'.2
  simpa only [add_zero, form] using clipped_le a b 0

end
end Halfspace.Y
