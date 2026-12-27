import Half.SelSmallCost

/-! # Region A reduces to the near-cell integral with budget 0.037 -/

namespace Halfspace.Two.Sel
open Real MeasureTheory Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ}

lemma max_moments (ha : dot a a = 1) (h₀ : ∀ i, 0 ≤ a i) :
    ∃ i, 0 < a i ∧ (∀ j, a j ≤ a i) ∧ a i ^ 4 ≤ beta a ∧ beta a ≤ a i ^ 2 := by
  rw [dot_self_eq] at ha
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra! he
    rw [he, sum_empty] at ha
    norm_num at ha
  obtain ⟨i,hi,hm⟩ := exists_max_image univ a hn
  refine ⟨i, ?_, fun j => hm j (mem_univ j), ?_, ?_⟩
  · by_contra! he
    have hz (j : Fin n) : a j = 0 := le_antisymm ((hm j (mem_univ j)).trans he) (h₀ j)
    simp [hz] at ha
  · exact single_le_sum (f := fun j => a j^4) (fun j _ => by positivity) hi
  · calc
      _ ≤ ∑ j, a i^2 * a j^2 := by
        refine sum_le_sum fun j hj => ?_
        rw [show a j^4 = a j^2*a j^2 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h₀ j) (hm j hj) 2) (sq_nonneg _)
      _ = _ := by rw [← mul_sum, ha, mul_one]

def SmallNear (rows : List ContactRow) : Prop :=
  ∀ {m : ℕ} (v : Fin m → ℝ) (b : ℝ) (i : Fin m),
    dot v v = 1 → (∀ j, 0 ≤ v j) → (∀ j, v j ≤ v i) → v i ≤ 0.20 →
    0 < b → beta v = b^2 → ¬ Contact rows v →
      (∫ z in nearSet v 2.75 b (1/(2*v i)) 1.245, tailAt v 2.75 b z) ≤ kappa*0.037

theorem small_nonneg {rows : List ContactRow} (hn : SmallNear rows)
    (ha : dot a a = 1) (h₀ : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 0.20) : Selects rows a := by
  obtain ⟨i,hi,hm,hl,hb⟩ := max_moments ha h₀
  let b := √(beta a)
  have hβ : 0 < beta a := (pow_pos hi 4).trans_le hl
  have hp : 0 < b := sqrt_pos.mpr hβ
  have he : beta a = b^2 := (sq_sqrt hβ.le).symm
  have hbi : b ≤ a i := le_of_sq_le_sq (by rw [← he]; exact hb) hi.le
  have hsmall : b^2 ≤ 0.04 := by nlinarith [hu i]
  have hd : 2.5 ≤ 1/(2*a i) := (le_div_iff₀ (by positivity)).mpr (by linarith [hu i])
  refine select_of_near ha (T := 2.75) (L := 1.245) (τ := 0.7)
    (by norm_num) hp he hsmall (by norm_num) hd ?_ ?_ (by norm_num) ?_ hi (hu i)
    (by norm_num) hl h₀ hu (fun _ hz => hz.1.1)
    (hn a b i ha h₀ hm (hu i) hp he) (small_cost hsmall)
  · field_simp
    linarith
  · intro j
    rw [abs_of_nonneg (h₀ j)]
    field_simp
    linarith [hm j]
  · nlinarith [pi_gt_d2]

end
end Halfspace.Two.Sel
