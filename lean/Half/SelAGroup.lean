import Half.SelACover

/-! # Assigning the active cells to radius groups -/

namespace Halfspace.Two.Sel.RegionA
open Real Q MeasureTheory
noncomputable section

structure Group (i : ℕ) (r u : ℝ) : Prop where
  index : i < 6
  rad : r ≤ (milli (topR i)).val
  start : (milli (first i)).val ≤ u
  stop : u < 3
  covers : ∀ P, 0 ≤ P → P ≤ 1/2 → Covered i r u P

lemma index_exists {r : ℝ} (hr : r ≤ 1.245) :
    ∃ i : ℕ, i < 6 ∧ r ≤ (milli (topR i)).val ∧
      (0 < i → (milli (topR (i-1))).val ≤ r) := by
  rcases le_total r (milli 692).val with h|h
  · exact ⟨0,by decide,h,by simp⟩
  rcases le_total r (milli 710).val with h₁|h₁
  · exact ⟨1,by decide,h₁,fun _ => h⟩
  rcases le_total r (milli 815).val with h₂|h₂
  · exact ⟨2,by decide,h₂,fun _ => h₁⟩
  rcases le_total r (milli 900).val with h₃|h₃
  · exact ⟨3,by decide,h₃,fun _ => h₂⟩
  rcases le_total r (milli 1050).val with h₄|h₄
  · exact ⟨4,by decide,h₄,fun _ => h₃⟩
  exact ⟨5,by decide,by norm_num [topR,val_milli]; linarith,fun _ => h₄⟩

variable {n : ℕ} {a : Fin n → ℝ} {b D : ℝ} {k l : Fin n → ℤ}

structure Setup (a : Fin n → ℝ) (b D : ℝ) : Prop where
  unit : dot a a = 1
  nonneg : ∀ i, 0 ≤ a i
  upper : ∀ i, |a i| ≤ 0.20
  pos : 0 < b
  cap : b ≤ 0.20
  moment : beta a = b^2
  start : 2.5 ≤ D
  excluded : ¬ Contact upperContacts a

lemma Setup.classify (h : Setup a b D) (hk : Active a 2.75 b D 1.245 k) :
    ∃ i, Group i (radius a k) (b*score a k) := by
  obtain ⟨z,hz,rfl⟩ := hk
  obtain ⟨hc,hz'⟩ := near_center h.unit hz (by norm_num) (by linarith [h.start])
  have hstop : b*score a (nearest a z) < 3 := by
    have hu : b*z < 2.75 := hz.1.1.2
    linarith only [hu,h.cap,mul_le_mul_of_nonneg_left (abs_le.mp hz').1 h.pos.le]
  obtain ⟨i,hi,hr,hl⟩ := index_exists hc.rad
  rcases Nat.eq_zero_or_pos i with rfl|hi'
  · have hrad : radius a (nearest a z) ≤ 0.692 := by
      norm_num [topR,val_milli] at hr; linarith
    have hh := (center_lower h.unit h.moment h.pos.le h.cap h.upper h.excluded h.start hc).2 hrad
    refine ⟨0,hi,hr,?_,hstop,fun _ hp hq => low_cover (radius_nonneg _ _) hrad hp hq hh⟩
    refine le_trans ?_ ((base_anti (radius_nonneg _ _) hrad).trans hh)
    norm_num [base,first,val_milli]
  obtain ⟨hq,hq',hp,hg⟩ := gap_ok ((gap_info hi).1.2.resolve_left hi'.ne')
  have hg' := gap_large h.unit h.moment h.pos.le (by norm_num : (0:ℝ)<0.20)
    (score_le (by norm_num) h.upper _) (center_large h.unit h.upper h.start hc) hr hq hq' hp hg
  rw [abs_of_pos hc.pos] at hg'
  exact ⟨i,hi,hr,hg',hstop,fun _ hp hq => high_cover hi' hi (hl hi') hr hp hq hg'⟩

lemma Setup.separate (h : Setup a b D) {i j : ℕ} (hk : Group i (radius a k) (b*score a k))
    (hl : Group j (radius a l) (b*score a l)) (hd : 1/2 < 0.20^2*mass (l-k)) :
    (gap i j : ℝ) ≤ |1000*(b*score a l)-1000*(b*score a k)| := by
  obtain ⟨hq,hq',hp,hg⟩ := gap_ok ((gap_info hk.index).2 j hl.index)
  have hr : radius a l+radius a k ≤ (milli (topR i+topR j)).val := by
    rw [val_milli, Nat.cast_add, add_div, add_comm]
    exact add_le_add (hk.rad.trans_eq (val_milli _)) (hl.rad.trans_eq (val_milli _))
  have hh := gap_between h.unit h.moment h.pos.le (by norm_num : (0:ℝ)<0.20) h.upper
    hd.le hr hq hq' hp hg
  rw [val_milli] at hh
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1000)]
  linarith

def bill (i : ℕ) (u : ℝ) := (micro (coeff i)).val / multiplier (decide (i ≠ 0)) u

lemma Setup.cluster_cost (h : Setup a b D) {i : ℕ}
    (hg : Group i (radius a k) (b*score a k)) {A : Set ℝ}
    (hc : Cluster a k 2.75 b D 1.245 0.20 A) (hA : MeasurableSet A) :
    (∫ z in A, tailAt a 2.75 b z) ≤ kappa * bill i (b*score a k) := by
  obtain ⟨P,hP⟩ := hc.peak h.nonneg h.pos (by linarith [h.start])
  obtain ⟨B,hb,hh,hr,hR,hp,hq,hu⟩ := hg.covers P hP.nonneg hP.half
  have ht : (milli 2750).val = 2.75 := by norm_num [val_milli]
  have hl : (milli 1245).val = 1.245 := by norm_num [val_milli]
  have hH : (milli 200).val = 0.20 := by norm_num [val_milli]
  have hm : ProjectionCap a (fun m => (RegionA.cap m).val) := by
    simp only [RegionA.cap, val_mul, val_nat, hH]
    exact projection_linear (by norm_num) h.upper
  have hf := Box.checked (B := B) (H := milli 200) (T := milli 2750) (L := milli 1245)
    (C := micro (coeff i)) (M := RegionA.cap) (D := D) (b := b) (a := a) (k := k) (A := A) (P := P) hb ⟨hr,hR,hp,hq,hu⟩
    (by rw [ht,hl,hH]; exact hc) hP hA (by rw [ht]; norm_num) h.pos
    (by rw [hH]; exact h.cap) (by rw [hl]; linarith [h.start]) (by rw [hH]; exact h.upper) hm
  rw [ht,hh,mul_comm] at hf
  have hu₀ : 0 < b*score a k := by
    have hx := (gap_info hg.index).1.1
    exact lt_of_lt_of_le (by rw [val_milli]; positivity) hg.start
  rw [bill, ← mul_div_assoc, le_div_iff₀ (by unfold multiplier; split <;> positivity)]
  exact hf

end
end Halfspace.Two.Sel.RegionA
