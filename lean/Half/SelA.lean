import Half.SelAGroup
import Half.SelSigns

/-! # Lemma S for maximum absolute coefficient at most 0.20 -/

namespace Halfspace.Two.Sel.RegionA
open Real Q MeasureTheory Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {b D : ℝ}

theorem Setup.sum (h : Setup a b D) (tag : (Fin n → ℤ) → ℕ)
    (V : Finset (Fin n → ℤ))
    (hg : ∀ k ∈ V, Group (tag k) (radius a k) (b*score a k))
    (hs : ∀ k ∈ V, ∀ l ∈ V, k ≠ l → 1/2 < 0.20^2*mass (k-l)) :
    ∑ k ∈ V, kappa*bill (tag k) (b*score a k) ≤ kappa*0.037 := by
  let loc := fun k => 1000*(b*score a k)
  let amt := fun k => 1000000*bill (tag k) (b*score a k)
  have ht (k) (hk : k ∈ V) : tag k < program.count := (hg k hk).index
  have hu (k) (hk : k ∈ V) : loc k < program.stop := by
    change 1000*(b*score a k) < (3000:ℕ)
    push_cast
    linarith [(hg k hk).stop]
  have hf (k) (hk : k ∈ V) : (program.first (tag k):ℝ) ≤ loc k := by
    have hh := (hg k hk).start
    rw [val_milli] at hh
    change (first (tag k):ℝ) ≤ 1000*(b*score a k)
    linarith
  have h₀ (k) (hk : k ∈ V) : (program.next 6 0 (tag k):ℝ) ≤ loc k := by
    simpa [Chain.next,program] using hf k hk
  have hd (k) (hk : k ∈ V) (l) (hl : l ∈ V) (hne : k ≠ l) :
      (program.gap (tag k) (tag l):ℝ) ≤ |loc l-loc k| :=
    h.separate (hg k hk) (hg l hl) (hs l hl k hk hne.symm)
  have hc (k) (hk : k ∈ V) (v : ℕ) (hv : program.first (tag k) ≤ v) (hl : (v:ℝ) ≤ loc k) :
      amt k ≤ program.cost (tag k) v := by
    have hh := charge_le (u := b*score a k) (hg k hk).index hv hl
    rw [val_micro (charge _ _), le_div_iff₀ (by norm_num)] at hh
    exact (mul_comm _ _).trans_le hh
  have hh := Chain.sound certificate V ht hu hf h₀ hd hc
  unfold amt at hh
  rw [← mul_sum] at hh
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ kappa_pos.le
  push_cast at hh
  linarith

theorem Setup.integral (h : Setup a b D) :
    (∫ z in nearSet a 2.75 b D 1.245, tailAt a 2.75 b z) ≤ kappa*0.037 := by
  classical
  have hex (k : Fin n → ℤ) : ∃ i, Active a 2.75 b D 1.245 k →
      Group i (radius a k) (b*score a k) := by
    by_cases hk : Active a 2.75 b D 1.245 k
    · obtain ⟨i,hi⟩ := h.classify hk
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun hh => (hk hh).elim⟩
  choose tag hg using hex
  obtain ⟨V,hV,hsep,hcost⟩ := greedy_near (T := 2.75) (L := 1.245) (D := D) (H := 0.20)
    h.nonneg (by norm_num) h.pos (by linarith [h.start])
    (fun k => kappa*bill (tag k) (b*score a k)) (fun k hk A hA hm hc =>
      h.cluster_cost (hg k hk) ⟨h.unit,hk,hA,fun _ hz => (hc _ hz).1,
        fun _ hz => (hc _ hz).2⟩ hm)
  exact hcost.trans (h.sum tag V (fun k hk => hg k (hV k hk)) hsep)

theorem small_near : SmallNear upperContacts := by
  intro m v b i hv h₀ hm hu hb he hn
  have hi : 0 < v i := by
    by_contra! h
    have hz (j) : v j = 0 := le_antisymm ((hm j).trans h) (h₀ j)
    simp [dot_self_eq,hz] at hv
  have hb' : b ≤ v i := by
    have h : beta v ≤ (v i)^2 := by
      calc
        _ ≤ ∑ j, v i^2*v j^2 := by
          refine sum_le_sum fun j _ => ?_
          rw [show v j^4 = v j^2*v j^2 by ring]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h₀ j) (hm j) 2) (sq_nonneg _)
        _ = _ := by rw [← mul_sum, ← dot_self_eq, hv, mul_one]
    exact le_of_sq_le_sq (he.symm.trans_le h) hi.le
  have hd : 2.5 ≤ 1/(2*v i) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h : Setup v b (1/(2*v i)) :=
    ⟨hv, h₀, fun j => by rw [abs_of_nonneg (h₀ j)]; exact (hm j).trans hu,
      hb,hb'.trans hu,he,hd,hn⟩
  exact h.integral

end
end Halfspace.Two.Sel.RegionA

namespace Halfspace.Two

theorem small_upperContacts : Small upperContacts 0.20 :=
  Sel.small_of_near Sel.RegionA.small_near

end Halfspace.Two
