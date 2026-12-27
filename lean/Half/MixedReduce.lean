import Half.MixedEnds

/-! # Reducing signed blocks of maximum two to the genuinely mixed case -/
namespace Halfspace.Two
open Real Finset
noncomputable section

/-- The radius changes exactly at d = 64. -/
def twoRadius (d : ℝ) : ℝ := if 64 ≤ d then 0.7 else 0.6

/-- Remaining target with h twos, m ones, q zeros in that order. -/
def MixedAt (h m : ℕ) (r : ℝ) : Prop :=
  ∀ {q : ℕ} (v : Fin (h+m+q) → ℝ) (δ : ℝ), dot v v = 1 →
    dot (G.mixed h m q) v = 0 → 0 < δ → δ ≤ r →
    Strict (G.mixed h m q + δ • v) → 2/π < W (G.mixed h m q + δ • v)

def MixedWin (h m : ℕ) : Prop := MixedAt h m (twoRadius (4*h+m))

lemma MixedAt.mono {h m : ℕ} {r R : ℝ} (hw : MixedAt h m R) (hr : r ≤ R) :
    MixedAt h m r := fun v δ hv ho hd hl => hw v δ hv ho hd (hl.trans hr)

def TwoWeights : Prop :=
  ∀ {n : ℕ} (k : Fin n → ℤ), 0 < mass k → (∑ i, k i) % 2 = 0 →
    (∀ i, |k i| ≤ 2) → Stable k (twoRadius (mass k))

lemma twoRadius_pos (d : ℝ) : 0 < twoRadius d := by unfold twoRadius; split <;> norm_num
lemma twoRadius_le (d : ℝ) : twoRadius d ≤ 0.7 := by unfold twoRadius; split <;> norm_num

variable {h m n q : ℕ} {k : Fin n → ℤ}

lemma flat.headSum (hk : flat k) (hd : mass k = m) (hm : m ≤ n)
    (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (hs : Antitone (fun i => |v (σ i)|)) :
    dot v (vec k) ≤ G.headSum (fun i => |v (σ i)|) m := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [G.head_front, ← G.dot_flat, dot_comm (G.flat m q)]
  exact hk.head hd v σ hs

/-- Split k into nested signed flats. The second flat has size h+m.
The cardinalities determine the parity and the score without sorting k. -/
def count (k : Fin n → ℤ) (j : ℤ) := ∑ i, if |k i| = j then 1 else (0:ℕ)

lemma split_two (hk : ∀ i, |k i| ≤ 2) (he : (∑ i, k i) % 2 = 0) :
    ∃ h m : ℕ, h = count k 2 ∧ m = count k 1 ∧ Even m ∧ h+m ≤ n ∧ mass k = 4*h+m ∧
      ∀ (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), Antitone (fun i => |v (σ i)|) →
        dot v (vec k) ≤ G.score (fun i => |v (σ i)|) h m := by
  let h := ∑ i, if |k i| = 2 then 1 else (0:ℕ)
  let m := ∑ i, if |k i| = 1 then 1 else (0:ℕ)
  let b := fun i => if |k i| = 2 then k i / 2 else 0
  let c := fun i => k i - b i
  have casesK (i : Fin n) : k i = -2 ∨ k i = -1 ∨ k i = 0 ∨ k i = 1 ∨ k i = 2 := by
    have := abs_le.mp (hk i)
    omega
  have hpar : (m:ℤ) = (∑ i, k i) - 2 * (∑ i, k i / 2) := by
    unfold m
    rw [Nat.cast_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases casesK i with h|h|h|h|h <;> rw [h] <;> norm_num
  have hm : Even m := by rw [Nat.even_iff]; omega
  have hn : h+m ≤ n := by
    calc
      h+m ≤ ∑ _ : Fin n, (1:ℕ) := by
        unfold h m
        rw [← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        split_ifs <;> omega
      _ = n := by simp
  have hb : flat b := by
    intro i
    unfold b
    rcases casesK i with h|h|h|h|h <;> rw [h] <;> norm_num
  have hc : flat c := by
    intro i
    unfold c b
    rcases casesK i with h|h|h|h|h <;> rw [h] <;> norm_num
  have hb' : mass b = h := by
    unfold h
    rw [mass,dot_self_eq,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold vec b
    rcases casesK i with h|h|h|h|h <;> rw [h] <;> norm_num
  have hc' : mass c = ((h+m : ℕ) : ℝ) := by
    unfold h m
    rw [mass,dot_self_eq,← sum_add_distrib,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold vec c b
    rcases casesK i with h|h|h|h|h <;> rw [h] <;> norm_num
  refine ⟨h,m,rfl,rfl,hm,hn,?_,fun v σ hs => ?_⟩
  · unfold h m
    rw [mass,dot_self_eq,Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold vec
    rcases casesK i with h|h|h|h|h <;> rw [h] <;> norm_num
  · have hv : vec k = vec b + vec c := by funext i; simp [vec,c]
    rw [hv,dot_add_right]
    exact add_le_add (hb.headSum hb' (by omega) v σ hs) (hc.headSum hc' hn v σ hs)

lemma MixedAt.of_cap {r : ℝ} (hr : 0 ≤ r) (win : MixedAt h m r) (hh : 0 < h) (hm : 2 ≤ m) (he : Even m)
    {a : Fin (h+m+q) → ℝ} (ha : dot a a = 1) (hf : Strict a)
    (hp : 0 < G.score a h m)
    (hc : (4*(h:ℝ)+m)^2 ≤ G.score a h m ^ 2 * (4*h+m+r^2)) :
    2/π < W a := by
  rw [G.score_mixed] at hp hc
  have hn : dot (G.mixed h m q) (G.mixed h m q) = 4*(h:ℝ)+m := by
    rw [G.mixed_norm]; push_cast; rfl
  obtain ⟨τ,v,hτ,hv,ho,heq,hu⟩ := G.perpendicular ha hf hn (by positivity) (G.mixed_zero hm he)
  let α := dot a (G.mixed h m q) / (4*h+m)
  have hα : 0 < α := by unfold α; positivity
  have hd : τ/α ≤ r := by
    rw [div_le_iff₀ hα]
    apply le_of_sq_le_sq _ (mul_nonneg hr hα.le)
    have hs : 1 ≤ α^2*(4*h+m+r^2) := by
      unfold α
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact hc
    change α^2*(4*h+m) + τ^2 = 1 at hu
    linarith
  have hscale : a = α • (G.mixed h m q + (τ/α) • v) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hα.ne']
    exact heq
  rw [hscale,W_smul _ hα]
  apply win v _ hv ho (div_pos hτ hα) hd
  intro x hx
  apply hf x
  rw [hscale,lin_smul,hx,mul_zero]

lemma sorted_two {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.7) (win : 0 < h → 2 ≤ m → MixedAt h m r) (he : Even m)
    {a : Fin (h+m+q) → ℝ} (ha : G.Bad 0.63662 a) (hw : W a ≤ 2/π)
    (hp : 0 < G.score a h m)
    (hc : (4*(h:ℝ)+m)^2 ≤ G.score a h m ^ 2 * (4*h+m+r^2)) :
    False := by
  have hc' := hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ hr hr' 2))
    (sq_nonneg _))
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero,add_zero] at hc'
    have hh : 0 < h := by
      by_contra! h0
      have : h = 0 := by omega
      simp [G.score,G.headSum,this] at hp
    exact G.pure_twos hh ha hw hp hc'
  by_cases hh : h = 0
  · subst h
    simp only [Nat.cast_zero,mul_zero,zero_add] at hc'
    have hn : 0 < m := by omega
    have aux {N : ℕ} (x : Fin N → ℝ) (hN : m ≤ N) (hx : G.Bad 0.63662 x)
        (hw' : W x ≤ 2/π) (hp' : 0 < G.score x 0 m)
        (hc'' : (m:ℝ)^2 ≤ G.score x 0 m ^ 2 * (m + 0.7^2)) : False := by
      obtain ⟨q',rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [G.score_flat] at hp' hc''
      exact G.sorted_flat hn he hx hw' hp' (by nlinarith [sq_nonneg (dot x (G.flat m q'))])
    exact aux a (by omega) ha hw hp hc'
  have hm' : 2 ≤ m := by have := he.two_dvd; omega
  exact hw.not_gt (MixedAt.of_cap hr (win (by omega) hm') (by omega) hm' he ha.unit ha.free hp hc)


lemma reduce_two_at {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.7) (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0) (hk : ∀ i, |k i| ≤ 2)
    (win : 0 < count k 2 → 2 ≤ count k 1 → MixedAt (count k 2) (count k 1) r) :
    Stable k r := by
  obtain ⟨h,m,hh,hm,he',hn,hsize,hscore⟩ := split_two hk he
  rw [← hh,← hm] at win
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hn
  intro w ho hw hf
  let v := vec k + w
  have hv : dot v v = mass k + dot w w := by rw [show v = _ from rfl,dot_add_self,ho,mass]; ring
  have hs : dot v (vec k) = mass k := by
    rw [dot_comm,show v = _ from rfl,dot_add_right,ho,add_zero]; rfl
  have hpos : 0 < dot v v := by rw [hv]; exact add_pos_of_pos_of_nonneg hd (dot_self_nonneg _)
  have hne : v ≠ 0 := fun h => hpos.ne' ((dot_self_eq_zero v).mpr h)
  have hp := inv_pos.mpr (hat_pos hne)
  have hdot : 0 < dot (hat v) (vec k) := by rw [hat_dot,hs]; exact mul_pos hp hd
  have hcap : mass k^2 ≤ dot (hat v) (vec k)^2 * (mass k + r^2) := by
    rw [hat_dot,hs,mul_pow,inv_pow,sq_sqrt hpos.le,inv_mul_eq_div,div_mul_eq_mul_div,
      le_div_iff₀ hpos,hv]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (sq_nonneg _)
  let b := fun i => |hat v i|
  let σ := Tuple.sortDesc b
  let a := fun i => b (σ i)
  have ha : Antitone a := Tuple.antitone_sortDesc b
  have hl : dot (hat v) (vec k) ≤ G.score a h m := hscore (hat v) σ ha
  have hu : dot a a = 1 := by
    simp only [dot_self_eq,a,b,sq_abs]
    rw [Equiv.sum_comp σ (fun i => hat v i ^ 2), ← dot_self_eq, hat_self hne]
  have hfn : Strict (hat v) := by
    intro x
    rw [hat,lin_smul]
    exact mul_ne_zero hp.ne' (hf x)
  by_contra! hw'
  have hweight : W a ≤ 2/π := by
    rw [show W a = W b from G.sort_weight b σ, show W b = W (hat v) from (X.reflect _).1,
      hat,W_smul v hp]
    exact hw'
  have hsmall : W a < 0.63662 :=
    hweight.trans_lt ((div_lt_iff₀ pi_pos).mpr (by linarith [pi_gt_d20]))
  have hmoment := (W_ge_abs a ((dot_self_eq a).symm.trans hu)).trans_lt hsmall
  have hbad : G.Bad 0.63662 a := by
    refine ⟨ha,fun i => abs_nonneg _,hu,fun x => ?_,hsmall,?_,hmoment⟩
    · rw [show lin a x = lin b (G.shuffle σ x) from (G.shuffled_lin σ x b).symm]
      exact (X.reflect _).2 hfn _
    · intro i
      exact ((le_abs_self _).trans (abs_le_first a i)).trans (by nlinarith)
  rw [hsize] at hcap
  exact sorted_two hr hr' win he' hbad hweight (hdot.trans_le hl)
    (hcap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdot.le hl 2) (by positivity)))

lemma reduce_two (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0) (hk : ∀ i, |k i| ≤ 2)
    (win : 0 < count k 2 → 2 ≤ count k 1 → MixedWin (count k 2) (count k 1)) :
    Stable k (twoRadius (mass k)) := by
  apply reduce_two_at (twoRadius_pos _).le (twoRadius_le _) hd he hk
  obtain ⟨h,m,hh,hm,_,_,hs,_⟩ := split_two hk he
  rw [hs,hh,hm]
  exact win

theorem pure_twos (hd : 0 < mass k) (he : (∑ i, k i) % 2 = 0)
    (hk : ∀ i, k i = 0 ∨ |k i| = 2) : Stable k (twoRadius (mass k)) := by
  have hmax (i) : |k i| ≤ 2 := by rcases hk i with h|h <;> simp [h]
  apply reduce_two hd he hmax
  intro _ hm
  have h0 : count k 1 = 0 := by
    apply sum_eq_zero
    intro i _
    rcases hk i with h|h <;> simp [h]
  omega

theorem two_of_mixed (win : ∀ h m : ℕ, 0 < h → 2 ≤ m → Even m → MixedWin h m) :
    TwoWeights := by
  intro n k hd he hk
  obtain ⟨h,m,hh,hm,he',_⟩ := split_two hk he
  rw [hm] at he'
  exact reduce_two hd he hk (fun hh' hm' => win _ _ hh' hm' he')

end
end Halfspace.Two
