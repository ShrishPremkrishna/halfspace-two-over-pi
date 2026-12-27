import Half.Cube
import Half.YcCheck

/-! # Soundness of the quadratic certificate -/

namespace Halfspace.FlatCert
open Finset
noncomputable section

variable {n M A H R : ℕ} (z : ℕ → ℝ)

def ev (n : ℕ) (z : ℕ → ℝ) (f : Row) : ℝ :=
  ∑ i ∈ range (n+2), (f i : ℝ) * z i

lemma ev_unit {i : ℕ} (hi : i < n+2) : ev n z (unit i) = z i := by
  simp [ev, unit, ite_mul, hi]

lemma ev_add (f g : Row) : ev n z (fun j => f j + g j) = ev n z f + ev n z g := by
  simp [ev, add_mul, sum_add_distrib]

lemma ev_sub (f g : Row) : ev n z (fun j => f j - g j) = ev n z f - ev n z g := by
  simp [ev, sub_mul, sum_sub_distrib]

lemma ev_mul (c : ℤ) (f : Row) : ev n z (fun j => c * f j) = (c : ℝ) * ev n z f := by
  simp [ev, mul_sum, mul_assoc]

lemma entries_nonneg {u : Rows} {fs : List Row} (h : matchesRows n u fs = true)
    (hf : ∀ f ∈ fs, 0 ≤ ev n z f) (l : ℕ) : 0 ≤ ev n z (entry u l) := by
  induction u generalizing fs l with
  | nil => simp [entry, ev]
  | cons r u ih =>
    cases fs with
    | nil => simp [matchesRows] at h
    | cons f fs =>
      simp only [matchesRows, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at h
      cases l with
      | zero =>
        refine (hf f (by simp)).trans (le_of_eq ?_)
        apply sum_congr rfl
        intro j hj
        rw [← h.1 j (mem_range.mp hj)]
        rfl
      | succ l =>
        exact ih h.2 (fun g hg => hf g (by simp [hg])) l

abbrev Mat := ℕ → ℕ → ℤ

def quad (n : ℕ) (z : ℕ → ℝ) (G : Mat) : ℝ :=
  ∑ i ∈ range (n+2), ∑ j ∈ range (n+2), (G i j : ℝ) * z i * z j

lemma quad_add (G K : Mat) :
    quad n z (fun i j => G i j + K i j) = quad n z G + quad n z K := by
  simp [quad, add_mul, sum_add_distrib]

lemma quad_sub (G K : Mat) :
    quad n z (fun i j => G i j - K i j) = quad n z G - quad n z K := by
  simp [quad, sub_mul, sum_sub_distrib]

lemma quad_mul (c : ℤ) (G : Mat) :
    quad n z (fun i j => c * G i j) = (c : ℝ) * quad n z G := by
  simp [quad, mul_sum, mul_assoc]

lemma quad_outer (f g : Row) :
    quad n z (fun i j => f i * g j) = ev n z f * ev n z g := by
  unfold quad ev
  rw [sum_mul]
  simp only [Int.cast_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma quad_list {α : Type} (l : List α) (F : α → Mat) :
    quad n z (fun i j => (l.map fun p => F p i j).sum) =
      (l.map fun p => quad n z (F p)).sum := by
  induction l with
  | nil => simp [quad]
  | cons p l ih => simp only [List.map_cons, List.sum_cons, quad_add, ih]

lemma quad_Q :
    quad n z (Q n) = (n : ℝ)^2 * (z (n+1)^2 - z (n-1)^2 - z n^2) -
      ∑ i : Fin n, ev n z (a n i)^2 := by
  unfold Q total
  rw [quad_sub, quad_mul, quad_sub, quad_sub, quad_outer, quad_outer, quad_outer,
    ev_unit z (by omega), ev_unit z (by omega), ev_unit z (by omega),
    quad_list z (List.range n) (fun k i j => a n k i * a n k j)]
  simp only [quad_outer, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    sum_range, Int.cast_mul, Int.cast_natCast, sq]

lemma quad_gap {C : ℕ} {u : Rows} {ps : Terms} (hu : ∀ l, 0 ≤ ev n z (entry u l)) :
    quad n z (gap n C u ps) ≤ (C : ℝ) * quad n z (Q n) := by
  unfold gap
  rw [quad_sub, quad_mul, Int.cast_natCast, quad_list z ps (cross u)]
  apply sub_le_self
  apply List.sum_nonneg
  intro v hv
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
  unfold cross
  rw [quad_mul, quad_add, quad_outer, show (fun i j => entry u p.1 j * entry u p.2.1 i) =
      (fun i j => entry u p.2.1 i * entry u p.1 j) from funext fun _ => funext fun _ => mul_comm _ _,
    quad_outer]
  exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hu _) (hu _)) (mul_nonneg (hu _) (hu _)))

lemma gap_comm (n C : ℕ) (u : Rows) (ps : Terms) (i j : ℕ) :
    gap n C u ps i j = gap n C u ps j i := by
  unfold gap Q total cross
  simp only [mul_comm (unit _ i) (unit _ j), mul_comm (a _ _ i) (a _ _ j),
    add_comm (entry _ _ i * entry _ _ j) (entry _ _ j * entry _ _ i)]

theorem matrix_sound (c : Certificate n M A H R)
    (hz : ∀ i ∈ range (n+2), 0 ≤ z i) (ht : z (n+1) = 1)
    (hf : ∀ f ∈ expected n M A H R c.codes, 0 ≤ ev n z f) :
    0 < quad n z (Q n) := by
  have h := c.matrix
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have hp (i j : ℕ) (hi : i ∈ range (n+2)) (hj : j ∈ range (n+2)) :
      (0 : ℝ) < gap n c.C c.u c.ps i j := by
    exact_mod_cast (show 0 < gap n c.C c.u c.ps i j from by
      rcases le_total i j with hij | hij
      · exact (h i (mem_range.mp hi) j (mem_range.mp hj)).resolve_left (not_lt.mpr hij)
      rw [gap_comm]
      exact (h j (mem_range.mp hj) i (mem_range.mp hi)).resolve_left (not_lt.mpr hij))
  have ht' : n+1 ∈ range (n+2) := by simp
  have h0 : 0 < quad n z (gap n c.C c.u c.ps) := by
    have aux := fun i hi j hj => mul_nonneg
      (mul_nonneg (hp i j hi hj).le (hz i hi)) (hz j hj)
    apply sum_pos' (fun i hi => sum_nonneg (aux i hi))
    exact ⟨_, ht', sum_pos' (aux _ ht') ⟨_, ht', by simpa [ht] using hp _ _ ht' ht'⟩⟩
  have h1 := h0.trans_le (quad_gap z (entries_nonneg z c.rows hf))
  exact pos_of_mul_pos_right h1 (by positivity)

end
end Halfspace.FlatCert
