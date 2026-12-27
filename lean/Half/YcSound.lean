import Half.YcChoices
import Half.YcData6
import Half.YcData8
import Half.YcData10

/-! # The three finite-dimensional norm bounds -/

namespace Halfspace.FlatCert
open Finset
noncomputable section

variable {n M A H R : ℕ} (v : Fin n → ℝ) (b r : ℝ)

def gaps (j : ℕ) : ℝ :=
  if h : j+1 < n then v ⟨j, by omega⟩ - v ⟨j+1,h⟩
  else if j = n-1 then b else if j = n then r else 1

lemma sum_coeff (j : ℕ) : ∑ i ∈ range n, a n i j = 0 := by
  unfold a
  by_cases h : j+1 < n
  · have hf : (range n).filter (fun i => i ≤ j) = range (j+1) := by
      ext i; simp; omega
    simp only [h, ite_true, sum_sub_distrib, ← sum_filter, hf, sum_const,
      card_range, nsmul_eq_mul]
    push_cast; ring
  simp [h]

lemma ev_diff (i : ℕ) (hi : i+1 < n) :
    ev n (gaps v b r) (a n i) - ev n (gaps v b r) (a n (i+1)) =
    (n : ℝ) * (v ⟨i, by omega⟩ - v ⟨i+1, hi⟩) := by
  have h : (fun j => a n i j - a n (i+1) j) = fun j => (n : ℤ) * unit i j := by
    funext j
    rcases lt_trichotomy j i with hj | hj | hj
    · simp [a, unit, hj.ne', not_le.mpr hj, show ¬i+1 ≤ j by omega]
    · subst j; simp [a, unit, hi]; ring
    · simp [a, unit, hj.ne, hj.le, show i+1 ≤ j by omega]
  rw [← ev_sub, h, ev_mul, ev_unit _ (by omega)]
  simp [gaps, hi]

lemma ev_coeff (hn : 2 ≤ n) (hs : ∑ i, v i = 0) (i : Fin n) :
    ev n (gaps v b r) (a n i) = (n : ℝ)*v i := by
  let z := gaps v b r
  let c := ev n z (a n 0) - n * v ⟨0, by omega⟩
  have h (j : ℕ) (hj : j < n) : ev n z (a n j) = n * v ⟨j,hj⟩ + c := by
    induction j with
    | zero => unfold c; ring
    | succ j ih =>
      have hh := ev_diff v b r j hj
      change ev n z _ - ev n z _ = _ at hh
      linarith only [hh, ih (by omega)]
  have hz : ∑ i : Fin n, ev n z (a n i) = 0 := by
    unfold ev
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← sum_mul, ← Int.cast_sum, Fin.sum_univ_eq_sum_range (fun i => a n i j), sum_coeff]
    simp
  simp_rw [h _ (Fin.isLt _)] at hz
  rw [sum_add_distrib, ← mul_sum, hs, mul_zero, zero_add, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hz
  have hc := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (show n ≠ 0 by omega))
  simpa only [hc, add_zero] using h i i.isLt

/-- The linear constraints after sorting. -/
structure Bounds (M A H R : ℕ) (v : Fin n → ℝ) (b r : ℝ) (hn : 2 ≤ n) : Prop where
  sorted : Antitone v
  centered : ∑ i, v i = 0
  oriented : 0 ≤ v ⟨0,by omega⟩ + v ⟨n-1,by omega⟩
  b0 : 0 ≤ b
  r0 : 0 ≤ r
  rest : r ≤ (R : ℝ)/1000
  top : v ⟨0,by omega⟩ + v ⟨1,by omega⟩ ≤ (A : ℝ)/1000
  bottom : -v ⟨n-1,by omega⟩ - v ⟨n-2,by omega⟩ ≤ (A : ℝ)/1000
  mixed : v ⟨0,by omega⟩ + b ≤ (H : ℝ)/1000
  single : b ≤ 0.721
  mean : MeanBound M v b r

variable {v b r}

theorem sound (cert : Certificate n M A H R) {hn : 2 ≤ n} (h : Bounds M A H R v b r hn) :
    dot v v + b^2 + r^2 < 1 := by
  let z := gaps v b r
  have hb : z (n-1) = b := by simp [z, gaps, show ¬ n-1+1 < n by omega]
  have hr : z n = r := by simp [z, gaps, show n ≠ n-1 by omega]
  have ht : z (n+1) = 1 := by simp [z, gaps, show n+1 ≠ n-1 by omega, show ¬ n+1+1 < n by omega]
  have hz (j : ℕ) (_ : j ∈ range (n+2)) : 0 ≤ z j := by
    unfold z gaps
    split
    · exact sub_nonneg.mpr (h.sorted (by exact Nat.le_succ _))
    split
    · exact h.b0
    split
    · exact h.r0
    exact zero_le_one
  have ha : ∀ i : Fin n, ev n z (a n i) = n * v i := ev_coeff v b r hn h.centered
  have h1 (i : ℕ) (hi : i < n) : ev n z (a n i) = n * v ⟨i,hi⟩ := ha ⟨i,hi⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : ∀ f ∈ linear n A H R, 0 ≤ ev n z f := by
    intro f hf
    simp only [linear, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    have ht' := ev_unit z (show n+1 < n+2 by omega)
    have hb' := ev_unit z (show n-1 < n+2 by omega)
    have hr' := ev_unit z (show n < n+2 by omega)
    rcases hf with (rfl|rfl|rfl|rfl|rfl)|hl
    · rw [ev_add, h1 _ (by omega), h1 _ (by omega)]
      exact by simpa only [mul_add] using mul_nonneg hn'.le h.oriented
    · rw [ev_sub, ev_mul, ev_mul, ht', hr', ht, hr]; push_cast; linarith [h.rest]
    · rw [ev_sub, ev_sub, ev_mul, ev_mul, ev_mul, ht', ht, h1 _ (by omega), h1 _ (by omega)]
      push_cast; linarith only [mul_le_mul_of_nonneg_left h.top hn'.le]
    · rw [ev_add, ev_add, ev_mul, ev_mul, ev_mul, ht', ht, h1 _ (by omega), h1 _ (by omega)]
      push_cast; linarith only [mul_le_mul_of_nonneg_left h.bottom hn'.le]
    · rw [ev_sub, ev_sub, ev_mul, ev_mul, ev_mul, ht', ht, hb', hb, h1 _ (by omega)]
      push_cast; linarith only [mul_le_mul_of_nonneg_left h.mixed hn'.le]
    · split at hl <;> simp at hl
      subst f
      rw [ev_sub, ev_mul, ev_mul, ht', ht, hb', hb]; push_cast; linarith [h.single]
  have hm : 0 < quad n z (Q n) := by
    apply matrix_sound z cert hz ht
    intro f hf
    simp only [expected, List.mem_append, List.mem_map, List.mem_range] at hf
    rcases hf with (⟨i,hi,rfl⟩|hf)|⟨code,_,rfl⟩
    · rw [ev_unit z hi]; exact hz _ (mem_range.mpr hi)
    · exact hl _ hf
    · exact expectation_nonneg z ht hb hr ha h.mean code
  rw [quad_Q, ht, hr, hb] at hm
  simp only [ha, mul_pow, ← mul_sum, ← dot_self_eq] at hm
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (n : ℝ))
  linarith only [hm]

end
end Halfspace.FlatCert
