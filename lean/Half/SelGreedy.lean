import Half.SelCenters

/-! # Greedy removal by increasing radius, with arbitrary cluster relation -/

namespace Halfspace.Two.Sel
open MeasureTheory Finset
noncomputable section

/-- A cluster estimate applies to any measurable piece whose labels are
close to k and have rank at least that of k. -/
theorem greedy {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {f : ℝ → ℝ} {E : Set ℝ} {tag : ℝ → ι} {rank cost : ι → ℝ}
    {close : ι → ι → Prop} (hr : ∀ i, close i i) (hs : ∀ i j, close i j → close j i)
    (ht : Measurable tag) (hm : MeasurableSet E) (hi : IntegrableOn f E)
    (S : Finset ι) (hS : ∀ z ∈ E, tag z ∈ S)
    (hc : ∀ k ∈ S, ∀ A ⊆ E, MeasurableSet A →
      (∀ z ∈ A, close k (tag z) ∧ rank k ≤ rank (tag z)) →
      (∫ z in A, f z) ≤ cost k) :
    ∃ V : Finset ι, V ⊆ S ∧ (∀ k ∈ V, ∀ j ∈ V, k ≠ j → ¬ close k j) ∧
      (∫ z in E, f z) ≤ ∑ k ∈ V, cost k := by
  classical
  induction S using Finset.strongInductionOn generalizing E with | _ S ih
  rcases S.eq_empty_or_nonempty with he|hne
  · have he' : E = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by simpa [he] using hS z hz
    exact ⟨∅, empty_subset _, by simp, by simp [he']⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image S rank hne
  let U := S.filter (close k)
  let A := {z | tag z ∈ U}
  have hA : MeasurableSet A := ht U.measurableSet
  have hsmall : S \ U ⊂ S := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    exact (mem_sdiff.mp (h hk)).2 (mem_filter.mpr ⟨hk, hr k⟩)
  obtain ⟨V,hV,hsep,hcost⟩ := ih (S \ U) hsmall (hm.diff hA)
    (hi.mono_set Set.sdiff_subset) (fun z hz => mem_sdiff.mpr ⟨hS z hz.1, hz.2⟩)
    (fun i hi' B hB => hc i (mem_sdiff.mp hi').1 B (hB.trans Set.sdiff_subset))
  have hn (j : ι) (hj : j ∈ V) : ¬ close k j := fun h =>
    (mem_sdiff.mp (hV hj)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hV hj)).1,h⟩)
  refine ⟨insert k V, insert_subset hk (hV.trans sdiff_subset), ?_, ?_⟩
  · intro i hi' j hj hij
    rcases mem_insert.mp hi' with rfl|hiV
    · rcases mem_insert.mp hj with rfl|hjV
      · exact (hij rfl).elim
      exact hn _ hjV
    rcases mem_insert.mp hj with rfl|hjV
    · exact fun h => hn _ hiV (hs _ _ h)
    exact hsep _ hiV _ hjV hij
  · rw [sum_insert (show k ∉ V from fun h => hn k h (hr k)), ← integral_inter_add_sdiff hA hi]
    refine add_le_add (hc k hk _ Set.inter_subset_left (hm.inter hA) ?_) hcost
    intro z hz
    exact ⟨(mem_filter.mp hz.2).2, hmin _ (hS z hz.1)⟩

variable {n : ℕ} {a : Fin n → ℝ}

lemma nearest_measurable (a : Fin n → ℝ) : Measurable (nearest a) :=
  measurable_pi_iff.mpr fun i => round_measurable.comp
    (show Measurable (fun z : ℝ => z * a i) by fun_prop)

def Active (a : Fin n → ℝ) (T b D L : ℝ) (k : Fin n → ℤ) :=
  ∃ z ∈ nearSet a T b D L, nearest a z = k

lemma active_finite {T b D L : ℝ} (h₀ : ∀ i, 0 ≤ a i) (hb : 0 < b) (hD : 0 < D) :
    Set.Finite {k | Active a T b D L k} := by
  refine (Set.finite_Icc (0 : Fin n → ℤ) (nearest a (T/b))).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨nearest_nonneg h₀ (hD.trans hz.1.1.1).le,
    nearest_mono h₀ ((lt_div_iff₀ hb).mpr (by rw [mul_comm]; exact hz.1.1.2)).le⟩

lemma mass_neg (k : Fin n → ℤ) : mass (-k) = mass k := by
  rw [mass, mass, dot_self_eq, dot_self_eq]
  simp [vec]

def Nearby (H : ℝ) (k l : Fin n → ℤ) := H^2 * mass (k-l) ≤ 1/2

theorem greedy_near {T b D L H : ℝ} (h₀ : ∀ i, 0 ≤ a i) (ht : 0 < T) (hb : 0 < b) (hD : 0 < D)
    (cost : (Fin n → ℤ) → ℝ)
    (hc : ∀ k, Active a T b D L k → ∀ A ⊆ nearSet a T b D L, MeasurableSet A →
      (∀ z ∈ A, Nearby H k (nearest a z) ∧ radius a k ≤ radius a (nearest a z)) →
      (∫ z in A, tailAt a T b z) ≤ cost k) :
    ∃ V : Finset (Fin n → ℤ), (∀ k ∈ V, Active a T b D L k) ∧
      (∀ k ∈ V, ∀ l ∈ V, k ≠ l → 1/2 < H^2 * mass (k-l)) ∧
      (∫ z in nearSet a T b D L, tailAt a T b z) ≤ ∑ k ∈ V, cost k := by
  have hf := active_finite (T := T) (L := L) h₀ hb hD
  have hi : IntegrableOn (tailAt a T b) (nearSet a T b D L) :=
    (tail_int a ht hb hD).mono_set fun _ hz => hz.1.1.1
  have hr (k : Fin n → ℤ) : Nearby H k k := by
    simp [Nearby, mass, dot, vec]
  have hs (k l : Fin n → ℤ) : Nearby H k l → Nearby H l k := by
    rw [Nearby, Nearby, ← neg_sub k l, mass_neg]
    exact id
  obtain ⟨V,hV,hsep,hcost⟩ := greedy (rank := radius a) (cost := cost) hr hs
    (nearest_measurable a) (near_measurable a T b D L) hi hf.toFinset
    (fun z hz => hf.mem_toFinset.mpr ⟨z,hz,rfl⟩)
    (fun k hk => hc k (hf.mem_toFinset.mp hk))
  exact ⟨V, fun _ hk => hf.mem_toFinset.mp (hV hk),
    fun _ hk _ hl h => lt_of_not_ge (hsep _ hk _ hl h), hcost⟩

end
end Halfspace.Two.Sel
