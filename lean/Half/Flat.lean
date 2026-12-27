import Half.FlatSorted
import Half.Reduction

/-! # Flat blocks with arbitrary signs and free coordinates

Sort the reflected unit normal. The sum on its first n positions is at
least the score on any signed flat of size n. This permits the use of
the sorted two-pair test even when some free coefficients are larger
than coefficients on the original support. -/
namespace Halfspace.Two

open Real Finset
noncomputable section
variable {m n q : ℕ} {k : Fin m → ℤ} {a : Fin m → ℝ}

lemma flat.values (hk : flat k) (i : Fin m) :
    k i = 0 ∨ k i = 1 ∨ k i = -1 := by
  have h := abs_le.mp (hk i)
  omega

lemma flat.size (hk : flat k) (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0) :
    ∃ n : ℕ, 0 < n ∧ Even n ∧ n ≤ m ∧ mass k = n := by
  let n := ∑ i, (k i).natAbs
  have hn : mass k = n := by
    rw [mass,dot_self_eq,show n = _ from rfl,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold vec
    rcases hk.values i with h|h|h <;> rw [h] <;> norm_num
  have hpar : (n:ℤ) = (∑ i, k i) + 2 * ∑ i, (if k i = -1 then (1:ℤ) else 0) := by
    unfold n
    rw [Nat.cast_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases hk.values i with h|h|h <;> rw [h] <;> norm_num
  refine ⟨n, ?_, ?_, ?_, hn⟩
  · rw [hn] at hd
    exact_mod_cast hd
  · rw [Nat.even_iff]
    omega
  · calc
      n ≤ ∑ _i : Fin m, 1 := by
        refine sum_le_sum fun i _ => ?_
        rcases hk.values i with h|h|h <;> rw [h] <;> norm_num
      _ = m := by simp

lemma flat.head {k : Fin (n+q) → ℤ} (hk : flat k) (hd : mass k = n)
    (v : Fin (n+q) → ℝ) (σ : Equiv.Perm (Fin (n+q)))
    (hs : Antitone (fun i => |v (σ i)|)) :
    dot v (vec k) ≤ dot (fun i => |v (σ i)|) (G.flat n q) := by
  let b (i : Fin (n+q)) := |v (σ i)|
  let c := if h : n < n+q then b ⟨n,h⟩ else 0
  have hc : 0 ≤ c := by unfold c b; split <;> simp
  have hleft (i : Fin (n+q)) (hi : i.val < n) : c ≤ b i := by
    unfold c
    split
    · exact hs (show i ≤ ⟨n,by omega⟩ from hi.le)
    exact abs_nonneg _
  have hright (i : Fin (n+q)) (hi : ¬i.val < n) : b i ≤ c := by
    unfold c
    rw [dite_eq_left (show n < n+q by omega)]
    exact hs (show (⟨n,by omega⟩ : Fin (n+q)) ≤ i from le_of_not_gt hi)
  have hpoint (i : Fin (n+q)) :
      v (σ i) * vec k (σ i) ≤ (if i.val < n then b i else 0) +
        c * (vec k (σ i)^2 - (if i.val < n then 1 else 0)) := by
    have hl : v (σ i) ≤ b i := le_abs_self _
    have hr : -v (σ i) ≤ b i := neg_le_abs _
    unfold vec
    by_cases hi : i.val < n
    · have hh := hleft i hi
      rcases hk.values (σ i) with h|h|h <;> rw [h] <;> norm_num [hi] <;> linarith
    · have hh := hright i hi
      rcases hk.values (σ i) with h|h|h <;> rw [h] <;> norm_num [hi] <;> linarith
  have hsum := sum_le_sum (s := univ) (fun i _ => hpoint i)
  have hmass : ∑ i, vec k (σ i)^2 = (n:ℝ) := by
    rw [Equiv.sum_comp σ (fun i => vec k i ^ 2), ← dot_self_eq]
    exact hd
  have hcard : (∑ i : Fin (n+q), if i.val < n then (1:ℝ) else 0) = n := by
    rw [G.Cert.first_sum (fun _ => 1) (by omega), G.head_front]
    simp [G.front]
  rw [sum_add_distrib, ← mul_sum,sum_sub_distrib,hmass,hcard,sub_self,mul_zero,add_zero,
    G.Cert.first_sum b (by omega), G.head_front] at hsum
  rw [dot_comm _ (G.flat n q), G.dot_flat, dot, ← Equiv.sum_comp σ (fun i => v i * vec k i)]
  exact hsum

/-- The closed .714 score cap for signed flats. -/
theorem flat_cap (hk : flat k) (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0)
    (ha : dot a a = 1) (hf : Strict a) (hp : 0 < dot a (vec k))
    (hc : mass k ^ 2 ≤ dot a (vec k)^2 * (mass k + 0.714^2)) : 2/π < W a := by
  obtain ⟨n,hn,he',hnm,hm⟩ := hk.size hd he
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hnm
  by_contra! hw
  let b := fun i => |a i|
  let σ := Tuple.sortDesc b
  let u := fun i => b (σ i)
  have hs : Antitone u := Tuple.antitone_sortDesc b
  have hscore : dot a (vec k) ≤ dot u (G.flat n q) := hk.head hm a σ hs
  have hu : dot u u = 1 := by
    simp only [dot_self_eq,u,b,sq_abs]
    rw [Equiv.sum_comp σ (fun i => a i ^ 2), ← dot_self_eq, ha]
  have hweight : W u ≤ 2/π := by
    rw [show W u = W b from G.sort_weight b σ, show W b = W a from (X.reflect a).1]
    exact hw
  have hsmall : W u < 0.63662 := by
    exact hweight.trans_lt ((div_lt_iff₀ pi_pos).mpr (by linarith [pi_gt_d20]))
  have hmoment := (W_ge_abs u ((dot_self_eq u).symm.trans hu)).trans_lt hsmall
  have hbad : G.Bad 0.63662 u := by
    refine ⟨hs,fun i => abs_nonneg _,hu,fun x => ?_,hsmall,?_,hmoment⟩
    · rw [show lin u x = lin b (G.shuffle σ x) from (G.shuffled_lin σ x b).symm]
      exact (X.reflect _).2 hf _
    · intro i
      exact ((le_abs_self _).trans (abs_le_first u i)).trans (by nlinarith)
  rw [hm] at hc
  exact G.sorted_flat hn he' hbad hweight (hp.trans_le hscore)
    (hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hscore 2) (by positivity)))

/-- Blocks §8, fifth alternative. All coordinates, including every zero of k,
enter the Euclidean bound on w. -/
theorem flat_stable (k : Fin m → ℤ) (hd : 0 < mass k)
    (he : (∑ i, k i) % 2 = 0) (hk : flat k) : Stable k 0.714 := by
  intro w ho hw hf
  let v := vec k + w
  have hv : dot v v = mass k + dot w w := by rw [show v = _ from rfl,dot_add_self,ho,mass]; ring
  have hs : dot v (vec k) = mass k := by
    rw [dot_comm,show v = _ from rfl,dot_add_right,ho,add_zero]; rfl
  have hpos : 0 < dot v v := by rw [hv]; exact add_pos_of_pos_of_nonneg hd (dot_self_nonneg _)
  have hne : v ≠ 0 := fun h => hpos.ne' ((dot_self_eq_zero v).mpr h)
  have hp := inv_pos.mpr (hat_pos hne)
  have hh : Strict (hat v) := by
    intro x
    rw [hat,lin_smul]
    exact mul_ne_zero hp.ne' (hf x)
  have hcap : mass k^2 ≤ dot (hat v) (vec k)^2 * (mass k + 0.714^2) := by
    rw [hat_dot,hs,mul_pow,inv_pow,sq_sqrt hpos.le,inv_mul_eq_div,div_mul_eq_mul_div,
      le_div_iff₀ hpos,hv]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (sq_nonneg _)
  have h := flat_cap hk hd he (hat_self hne) hh (by rw [hat_dot,hs]; exact mul_pos hp hd) hcap
  rwa [hat, W_smul v hp] at h

/-- Discharge the flat alternative of Listed at any smaller nonnegative radius. -/
theorem flat_contact {rows : List ContactRow} {r : ℝ} (ha : dot a a = 1) (hf : Strict a) (h : Near rows a k r)
    (hk : flat k) (hr : r ≤ 0.714) : 2/π < W a :=
  h.win ha hf ((flat_stable k h.pos h.parity hk).mono h.nonneg hr)

end
end Halfspace.Two

namespace Halfspace

open Real Finset

/-- Every even signed flat wins throughout its closed Euclidean ball in the
perpendicular space. The dimensions of the block and free tail are unrestricted. -/
theorem flat_block {m : ℕ} (k : Fin m → ℤ) (w : Fin m → ℝ)
    (hk : ∀ i, |k i| ≤ 1) (hn : 0 < ∑ i, (k i : ℝ)^2)
    (he : (∑ i, k i) % 2 = 0) (ho : ∑ i, (k i : ℝ)*w i = 0)
    (hw : ∑ i, w i^2 ≤ (0.714:ℝ)^2)
    (hf : ∀ x, lin (fun i => (k i : ℝ) + w i) x ≠ 0) :
    2/π < W (fun i => (k i : ℝ) + w i) :=
  Two.flat_stable k (by rw [Two.mass,dot_self_eq]; exact hn) he hk w ho
    (by rw [dot_self_eq]; exact hw) hf

end Halfspace
