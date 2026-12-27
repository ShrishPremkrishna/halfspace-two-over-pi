import Half.SelPotential

/-! # The actual active cells are an ordered finite family -/

namespace Halfspace.Two.Sel.Path
open Real MeasureTheory Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k l m : Fin n → ℤ} {T b D L z : ℝ}

def part (a : Fin n → ℝ) (T b D L : ℝ) (k : Fin n → ℤ) :=
  excessSet a T b D L ∩ {z | nearest a z = k}

def Hit (a : Fin n → ℝ) (T b D L : ℝ) (k : Fin n → ℤ) :=
  (part a T b D L k).Nonempty

lemma part_measurable (a : Fin n → ℝ) (T b D L : ℝ) (k : Fin n → ℤ) :
    MeasurableSet (part a T b D L k) :=
  (excess_measurable a T b D L).inter (nearest_measurable a (measurableSet_singleton _))

lemma hit_finite (h₀ : ∀ i, 0 ≤ a i) (hb : 0 < b) (hD : 0 < D) :
    Set.Finite {k | Hit a T b D L k} := by
  refine (active_finite (T := T) (L := L) h₀ hb hD).subset ?_
  rintro k ⟨z,hz,hk⟩
  exact ⟨z,excess_near hz,hk⟩

lemma Hit.parity (hk : Hit a T b D L k) : (∑ i, k i) % 2 = 0 := by
  obtain ⟨_,hz,rfl⟩ := hk
  exact positive_even (excess_near hz).1.2

lemma Hit.comparable (h₀ : ∀ i, 0 ≤ a i) (hk : Hit a T b D L k) (hl : Hit a T b D L l) :
    k ≤ l ∨ l ≤ k := by
  obtain ⟨x,_,rfl⟩ := hk
  obtain ⟨y,_,rfl⟩ := hl
  exact (le_total x y).imp (nearest_mono h₀) (nearest_mono h₀)

lemma Hit.score_lt (h₀ : ∀ i, 0 ≤ a i) (hk : Hit a T b D L k) (hl : Hit a T b D L l)
    (h : k < l) : score a k < score a l := by
  have hne := h.ne
  obtain ⟨x,_,rfl⟩ := hk
  obtain ⟨y,_,rfl⟩ := hl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hp : 0 < a i := (h₀ i).lt_of_ne (by
    intro he
    exact hi (by simp [nearest,← he]))
  unfold score dot
  apply sum_lt_sum
  · intro j _
    refine mul_le_mul_of_nonneg_left ?_ (h₀ j)
    unfold vec
    exact_mod_cast h.le j
  · refine ⟨i,mem_univ i,mul_lt_mul_of_pos_left ?_ hp⟩
    unfold vec
    exact_mod_cast (h.le i).lt_of_ne hi

lemma Hit.ordered (h₀ : ∀ i, 0 ≤ a i) (hk : Hit a T b D L k) (hl : Hit a T b D L l)
    (h : score a k ≤ score a l) : k ≤ l := by
  rcases Hit.comparable h₀ hk hl with hkl|hlk
  · exact hkl
  by_contra hn
  exact h.not_gt (Hit.score_lt h₀ hl hk (lt_of_le_not_ge hlk hn))

lemma mass_increment (hk : Hit a T b D L k) (hl : Hit a T b D L l) (hne : k ≠ l) :
    2 ≤ mass (l-k) := by
  obtain ⟨i,hi,he⟩ := change_even hk.parity hl.parity hne.symm
  have : (1:ℝ) ≤ i := by exact_mod_cast hi
  linarith

lemma mass_two_steps (h₀ : ∀ i, 0 ≤ a i) (hk : Hit a T b D L k)
    (hl : Hit a T b D L l) (hm : Hit a T b D L m)
    (h₁ : score a k < score a l) (h₂ : score a l < score a m) :
    4 ≤ mass (m-k) := by
  have hkl := Hit.ordered h₀ hk hl h₁.le
  have hlm := Hit.ordered h₀ hl hm h₂.le
  have hh : 0 ≤ dot (vec (m-l)) (vec (l-k)) := by
    refine sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · unfold vec
      exact_mod_cast sub_nonneg.mpr (hlm i)
    · unfold vec
      exact_mod_cast sub_nonneg.mpr (hkl i)
  have h₃ := mass_increment hk hl (by rintro rfl; exact lt_irrefl _ h₁)
  have h₄ := mass_increment hl hm (by rintro rfl; exact lt_irrefl _ h₂)
  rw [show m-k = m-l+(l-k) by abel, mass, vec_add, dot_add_self, ← mass, ← mass]
  linarith

def left (a : Fin n → ℝ) (T b D L : ℝ) (k : Fin n → ℤ) :=
  (∫ z in part a T b D L k ∩ Set.Iic (score a k), excessAt a T b L z)/kappa

def right (a : Fin n → ℝ) (T b D L : ℝ) (k : Fin n → ℤ) :=
  (∫ z in part a T b D L k ∩ Set.Ioi (score a k), excessAt a T b L z)/kappa

theorem split_cells (ht : 0 < T) (hb : 0 < b) (hd : 0 < D)
    {V : Finset (Fin n → ℤ)} (hv : ∀ k, k ∈ V ↔ Hit a T b D L k) :
    (∫ z in excessSet a T b D L, excessAt a T b L z) =
      kappa * ∑ k ∈ V, (left a T b D L k + right a T b D L k) := by
  have he : excessSet a T b D L = ⋃ k ∈ V, part a T b D L k := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun hz => ⟨nearest a z,(hv _).mpr ⟨z,hz,rfl⟩,hz,rfl⟩,
      fun ⟨_,_,hz⟩ => hz.1⟩
  have hi (k : Fin n → ℤ) : IntegrableOn (excessAt a T b L) (part a T b D L k) :=
    (excess_int a ht hb hd L).mono_set fun _ hz => hz.1.1.1
  have hs : Set.Pairwise (V : Set (Fin n → ℤ)) (Function.onFun Disjoint (part a T b D L)) := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr fun z h₁ h₂ => h (h₁.2.symm.trans h₂.2)
  rw [he, integral_biUnion_finset V (fun _ _ => part_measurable _ _ _ _ _ _) hs
    (fun k _ => hi k), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [left,right, ← add_div,mul_div_cancel₀ _ kappa_pos.ne',
    ← integral_inter_add_sdiff (measurableSet_Iic (a := score a k)) (hi k),
    Set.sdiff_eq,Set.compl_Iic]

end
end Halfspace.Two.Sel.Path
