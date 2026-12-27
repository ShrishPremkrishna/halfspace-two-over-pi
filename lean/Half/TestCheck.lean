import Half.TestMargins

/-! # A sound direct checker, including arbitrary free signs -/
namespace Halfspace.Two.Test
open Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {p : Plan} {f : Cubic} {a : Prices}

def types (g : Groups) : List ℕ := 0 :: g.map Prod.fst

def freq (g : Groups) (a : ℕ) := groupSum g fun b => if b = a then (1:ℕ) else 0

def check (g : Groups) (p : Plan) (f : Cubic) (a : Prices) : Bool :=
  guard g p && (types g).all fun i =>
    decide (0 < a.single i ∧ 1 ≤ loneMargin g p f a i) &&
    (types g).all fun j =>
      if i = j ∧ i ≠ 0 ∧ freq g i < 2 then true
      else decide (0 < a.pair i j ∧ 0 ≤ pairMargin g p f a i j)

lemma Matches.type_mem (hw : Matches w g) (i : Fin n) : w i ∈ types g := by
  by_cases h : w i = 0
  · simp [types, h]
  have hi : w i ∈ (active w).val.map w :=
    Multiset.mem_map.mpr ⟨i, show i ∈ active w by simp [active, h], rfl⟩
  rw [show (active w).val.map w = (expand g : Multiset ℕ) from hw] at hi
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp (show w i ∈ expand g from hi)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,(List.mem_replicate.mp he).2.symm⟩)

lemma Matches.freq_two (hw : Matches w g) {i j : Fin n} (hij : i ≠ j)
    (h : w i = w j) (hi : w i ≠ 0) : 2 ≤ freq g (w i) := by
  rw [freq, ← hw.sum_all _ (by simp [Ne.symm hi]), ← sum_filter, sum_const, smul_eq_mul,
    mul_one]
  have he : ({i,j} : Finset (Fin n)) ⊆ univ.filter (fun l => w l = w i) := by
    intro m hm
    rcases mem_insert.mp hm with rfl|hm
    · simp
    · rw [mem_singleton.mp hm]; simp [h]
  simpa [hij] using card_le_card he

lemma checked_rows (hw : Matches w g) (hc : check g p f a = true) :
    checkRows (a.row w) (matrix w g p f) = true := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp hc
  have hv := valid hw hs
  apply decide_eq_true
  intro i j
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc _ (hw.type_mem i))
  by_cases h : i = j
  · subst j
    obtain ⟨ha,hm⟩ := of_decide_eq_true h₁
    refine ⟨by simpa [Prices.row] using ha, matrix_swap hw hv f i i, ?_⟩
    simpa only [ite_true, lone_margin p f a hw] using hm
  · have ht := List.all_eq_true.mp h₂ _ (hw.type_mem j)
    rw [ite_eq_right (fun he => (hw.freq_two h he.1 he.2.1).not_gt he.2.2)] at ht
    obtain ⟨ha,hm⟩ := of_decide_eq_true ht
    refine ⟨by simpa [Prices.row,h] using ha, matrix_swap hw hv f i j, ?_⟩
    simpa only [ite_eq_right h, pair_margin p f a hw h] using hm

theorem checked (hw : Matches w g) (hc : check g p f a = true) : Stable (block w) p.r := by
  have hv := valid hw (Bool.and_eq_true_iff.mp hc).1
  obtain ⟨c,he⟩ := hv.err
  exact stable_of_charge hv.mass_pos hv.prob_pos hv.rad le_rfl hv.slope hv.height hv.drift
    zero_le_one (by simp) he hv.denom_pos (checked_rows hw hc) (identity hw hv f)

/-- A coordinate reflection also reflects the perturbation, which
need not be small enough to preserve signs. -/
lemma reflect_stable {k : Fin n → ℤ} {r : ℝ}
    (hs : Stable (block fun i => (k i).natAbs) r) : Stable k r := by
  intro v ho hv hf
  let b := block fun i => (k i).natAbs
  let y := fun i => if k i < 0 then -v i else v i
  have hb (i : Fin n) : vec b i = if k i < 0 then -vec k i else vec k i := by
    by_cases h : k i < 0
    · simp [b, vec, block, h, abs_of_neg h]
    · simp [b, vec, block, h, abs_of_nonneg (le_of_not_gt h)]
  have ho' : dot (vec b) y = 0 := by
    rw [← ho]
    exact sum_congr rfl fun i _ => by rw [hb]; unfold y; split <;> simp
  have hv' : dot y y ≤ r^2 := by
    rw [dot_self_eq] at hv ⊢
    simpa [y, ite_pow] using hv
  have he (i : Fin n) : (vec b + y) i =
      if k i < 0 then -(vec k + v) i else (vec k + v) i := by
    simp only [Pi.add_apply, hb, y]
    split <;> ring
  have hf' : Strict (vec b + y) := by
    intro x
    let z := fun i => if k i < 0 then !(x i) else x i
    have hz : lin (vec b + y) x = lin (vec k + v) z := by
      apply sum_congr rfl
      intro i _
      rw [he]
      unfold z
      split <;> simp only [sg_not, mul_neg, neg_mul]
    rw [hz]
    exact hf z
  have h := hs y ho' hv' hf'
  have he' : (fun i => |(vec b + y) i|) = (fun i => |(vec k + v) i|) := by
    funext i
    rw [he]; split <;> simp only [abs_neg]
  rw [← (X.reflect (vec k + v)).1, ← he', (X.reflect _).1]
  exact h

theorem checked_signed {k : Fin n → ℤ} (hw : Matches (fun i => (k i).natAbs) g)
    (hc : check g p f a = true) : Stable k p.r :=
  reflect_stable (checked hw hc)

end Halfspace.Two.Test
