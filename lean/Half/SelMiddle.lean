import Half.SelTransfer
import Half.SelSigns
import Half.Permutations

/-! # Joining sorted potential boxes and the complementary tree range -/

namespace Halfspace.Two.Sel
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {rows : List ContactRow}

lemma multiplicity_perm (k : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    multiplicity (k ∘ σ) j = multiplicity k j := by
  have he := Equiv.sum_comp σ (fun i => if (k i).natAbs = j then (1:ℕ) else 0)
  simpa only [multiplicity, Function.comp_apply, ← sum_filter, sum_const, smul_eq_mul, mul_one] using he

lemma listed_perm {k : Fin n → ℤ} {r : ℝ} (h : Listed rows k r) (σ : Equiv.Perm (Fin n)) :
    Listed rows (k ∘ σ) r := by
  have hm : mass (k ∘ σ) = mass k := by
    rw [mass, mass, dot_self_eq, dot_self_eq]
    exact Equiv.sum_comp σ (fun i => vec k i^2)
  have hr : ratio (k ∘ σ) = ratio k := by
    rw [ratio, ratio, hm]
    exact congrArg (· / mass k) (Equiv.sum_comp σ (fun i => vec k i^4))
  rcases h with ⟨hf,h⟩|⟨hd,hq,h⟩|⟨row,hin,⟨hu,hc⟩,h⟩
  · exact Or.inl ⟨fun i => hf (σ i),h⟩
  · exact Or.inr (Or.inl ⟨by rwa [hm],by rwa [hr],h⟩)
  · exact Or.inr (Or.inr ⟨row,hin,⟨fun i => hu (σ i),by simpa only [multiplicity_perm] using hc⟩,h⟩)

lemma selects_perm (σ : Equiv.Perm (Fin n)) (h : Selects rows (a ∘ σ)) : Selects rows a := by
  intro hf
  have he : F (a ∘ σ) = F a := by
    rw [F, F, ← Ex_equiv (G.shuffle σ) (fun x => |lin a x|)]
    simp only [G.shuffled_lin,Function.comp_def]
  obtain ⟨k,r,hk⟩ := h (he.trans_lt hf)
  have hm : mass (k ∘ σ.symm) = mass k := by
    rw [mass, mass, dot_self_eq, dot_self_eq]
    exact Equiv.sum_comp σ.symm (fun i => vec k i^2)
  have hs : dot a (vec (k ∘ σ.symm)) = dot (a ∘ σ) (vec k) := by
    rw [dot, ← Equiv.sum_comp σ (fun i => a i*vec (k ∘ σ.symm) i)]
    simp [dot,vec]
  refine ⟨k ∘ σ.symm,r,?_,?_,hk.nonneg,listed_perm hk.listed _,?_,?_⟩
  · rw [hm]; exact hk.pos
  · rw [show ∑ i, (k ∘ σ.symm) i = ∑ i, k i from Equiv.sum_comp σ.symm k]
    exact hk.parity
  · rw [hs]; exact hk.forward
  · rw [hm,hs]; exact hk.cap

namespace Path

/-- Data shared by each sorted box and the complementary tree. The
maximum is a real number h with a witness, so no inhabited dimension
or distinguished coordinate is needed in the statement. -/
structure Normalized (a : Fin n → ℝ) (h b : ℝ) : Prop where
  unit : dot a a = 1
  nonneg : ∀ i, 0 ≤ a i
  sorted : Antitone a
  top : ∀ i, a i ≤ h
  attained : ∃ i, a i = h
  positive : 0 < b
  moment : beta a = b^2
  bounds : h^2 ≤ b ∧ b ≤ h

def Certified (rows : List ContactRow) (a : Fin n → ℝ) (b : ℝ) : Prop :=
  ∃ (ρ : Type) (s : Table ρ) (T D L : ℝ), Verified s ∧ 0 < T ∧ 0 < D ∧ s.b₀ ≤ b ∧
    kappa*s.budget ≤ credit a T b D L ∧ (¬ Contact rows a → ∃ v, Fits s a T b D L v)

lemma Certified.selects {h b : ℝ} (ha : Normalized a h b) (hc : Certified rows a b) :
    Selects rows a := by
  obtain ⟨_,s,T,D,L,hs,ht,hd,hb,hc,hv⟩ := hc
  exact select_of_potential hs ha.unit ha.nonneg ht ha.positive hd hb hc hv

theorem middle_of_sorted {H L : ℝ}
    (h : ∀ {m : ℕ} (v : Fin m → ℝ) (h b : ℝ), Normalized v h b → H < h → h < L →
      Selects rows v) : Middle rows H L := by
  rintro m v hv ⟨j,hj⟩ hu
  let w := fun i => |v i|
  let σ := Tuple.sortDesc w
  let u := w ∘ σ
  have h₀ (i) : 0 ≤ u i := abs_nonneg _
  have he : dot u u = 1 := by
    rw [dot_self_eq]
    change ∑ i, |v (σ i)|^2 = 1
    simp only [sq_abs]
    rw [Equiv.sum_comp σ (fun i => v i^2), ← dot_self_eq, hv]
  obtain ⟨i,hi,hm,hl,hb⟩ := max_moments he h₀
  have hpos : 0 < beta u := (pow_pos hi 4).trans_le hl
  let b := √(beta u)
  have hp : 0 < b := sqrt_pos.mpr hpos
  have hβ : beta u = b^2 := (sq_sqrt hpos.le).symm
  have h₁ : u i^2 ≤ b := by
    apply le_of_sq_le_sq _ hp.le
    rw [← hβ, ← pow_mul]
    exact hl
  have h₂ : b ≤ u i := le_of_sq_le_sq (hβ.symm.trans_le hb) hi.le
  have hh : H < u i := by
    refine lt_of_lt_of_le ?_ (hm (σ.symm j))
    simpa [u,w] using hj
  exact selects_signs (selects_perm σ (h u (u i) b
    ⟨he,h₀,Tuple.antitone_sortDesc w,hm,⟨i,rfl⟩,hp,hβ,h₁,h₂⟩ hh (hu (σ i))))

/-- Split at a moment threshold. The overlap at B may be assigned to
either argument by weakening its hypotheses. -/
theorem middle_of_potentials {H L B : ℝ}
    (boxes : ∀ {m : ℕ} (v : Fin m → ℝ) (h b : ℝ), Normalized v h b → H < h → h < L →
      b ≤ B → ¬ Contact rows v → Certified rows v b)
    (tree : ∀ {m : ℕ} (v : Fin m → ℝ) (h b : ℝ), Normalized v h b → H < h → h < L →
      B < b → Selects rows v) : Middle rows H L := by
  refine middle_of_sorted fun v h b hv hlo hhi => ?_
  rcases le_or_gt b B with hb|hb
  · intro hf
    by_contra hn
    exact hn ((boxes v h b hv hlo hhi hb hn).selects hv hf)
  exact tree v h b hv hlo hhi hb

end Path
end
end Halfspace.Two.Sel
