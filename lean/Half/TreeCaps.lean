import Half.TreeBox
import Half.SelCoverage

/-! # Uniform caps for profiles of ones and twos

The seven exceptional radii below 700 are read against the actual list.
No search-generated assumption about stability enters the checker. -/
namespace Halfspace.Two.Trees
open Finset Real
open Halfspace.G (headSum entry)
noncomputable section

/-- h twos and k ones, radius in thousandths. -/
def pairRad (h k : ℕ) : ℕ :=
  if h = 0 then 714
  else if h = 1 ∧ (k = 4 ∨ k = 6) then 600
  else if h = 1 ∧ k = 8 then 654
  else if h = 2 ∧ k = 6 then 600
  else if h = 2 ∧ k = 8 then 675
  else if h = 5 ∧ k = 4 then 660
  else if h = 7 ∧ k = 4 then 690
  else 700

def pairKeys := (List.range 81).flatMap fun j =>
  ((List.range (j/2)).reverse.map fun i =>
    let h := i+1
    let k := 2*j-4*h
    (k,h,pairRad h k))

def pairRows := (contacts2.filter (fun r => decide (r.n3 = 0 ∧ r.n4 = 0 ∧ r.n5 = 0))).map
  (fun r => (r.n1,r.n2,r.milli))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma pairRows_ok : pairRows = pairKeys := by decide +kernel

lemma pair_row {h k : ℕ} (hp : 0 < h) (he : k % 2 = 0) (hd : 4*h+k ≤ 160) :
    ∃ row ∈ upperContacts, row.n1 = k ∧ row.n2 = h ∧ row.n3 = 0 ∧ row.n4 = 0 ∧
      row.n5 = 0 ∧ row.milli = pairRad h k := by
  have hm : (k,h,pairRad h k) ∈ pairKeys := by
    refine List.mem_flatMap.mpr ⟨(4*h+k)/2,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨h-1,?_,?_⟩
    · rw [List.mem_reverse,List.mem_range]; omega
    · simp only [show h-1+1=h by omega,show 2*((4*h+k)/2)-4*h=k by omega]
  rw [← pairRows_ok,pairRows,List.mem_map] at hm
  obtain ⟨row,hr,heq⟩ := hm
  rw [List.mem_filter,decide_eq_true_eq] at hr
  simp only [Prod.mk.injEq] at heq
  exact ⟨row,by simp only [upperContacts,List.mem_append]; tauto,
    heq.1,heq.2.1,hr.2.1,hr.2.2.1,hr.2.2.2,heq.2.2⟩

variable {n h k t : ℕ} {a : Fin n → ℝ} {xs : Box}
def pair (n h k : ℕ) (i : Fin n) : ℤ :=
  (if i.val < h then 1 else 0) + (if i.val < h+k then 1 else 0)

lemma vec_pair : vec (pair n h k) = G.Cert.block n h k := by
  ext i
  simp [vec,pair,G.Cert.block,apply_ite Int.cast]

lemma pair_mass (hn : h+k ≤ n) : mass (pair n h k) = 4*(h:ℝ)+k := by
  rw [mass,vec_pair,G.Cert.block_norm hn]

lemma count_first {l : ℕ} (hl : l ≤ n) : (univ.filter fun i : Fin n => i.val < l).card = l := by
  have he : (univ.filter fun i : Fin n => i.val < l) = Finset.univ.image
      (fun i : Fin l => (⟨i.val,by omega⟩ : Fin n)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image,Fin.ext_iff]
    exact ⟨fun hi => ⟨⟨_,hi⟩,rfl⟩,by rintro ⟨j,hj⟩; exact hj ▸ j.isLt⟩
  rw [he,card_image_of_injective _ (by intro i j hij; exact Fin.ext (congrArg (Fin.val (n := n)) hij))]
  simp

lemma pair_sum (hn : h+k ≤ n) : (∑ i, pair n h k i) = (h:ℤ) + (h+k:ℕ) := by
  simp only [pair,sum_add_distrib,sum_boole,count_first hn,count_first (show h ≤ n by omega)]

lemma pair_mult (hn : h+k ≤ n) : multiplicity (pair n h k) 2 = h ∧
    multiplicity (pair n h k) 1 = k := by
  have h₂ : multiplicity (pair n h k) 2 = h := by
    have he (i : Fin n) : (pair n h k i).natAbs = 2 ↔ i.val < h := by
      unfold pair; split_ifs <;> omega
    simpa only [multiplicity,he] using (count_first (show h ≤ n by omega))
  have h₃ : multiplicity (pair n h k) 3 = 0 := by
    apply Sel.mult_zero; intro i; unfold pair; split_ifs <;> omega
  have hm := Sel.mass_counts (k := pair n h k) (by intro i; unfold pair; split_ifs <;> omega)
  rw [pair_mass hn,h₂,h₃,Nat.cast_zero] at hm
  exact ⟨h₂,by exact_mod_cast (show (multiplicity (pair n h k) 1:ℝ) = k by linarith)⟩

lemma pair_listed (hn : h+k ≤ n) (he : k%2 = 0) (hd : 4*h+k ≤ 160) :
    Listed upperContacts (pair n h k) ((pairRad h k:ℝ)/1000) := by
  by_cases hh : h = 0
  · subst h
    left
    exact ⟨by intro i; unfold pair; split_ifs <;> norm_num; omega,by norm_num [pairRad]⟩
  obtain ⟨r,hr,h₁,h₂,h₃,h₄,h₅,hv⟩ := pair_row (by omega : 0 < h) he hd
  obtain ⟨m₂,m₁⟩ := pair_mult hn
  have hm (i : Fin n) : (pair n h k i).natAbs ≤ 2 := by unfold pair; split_ifs <;> omega
  right; right
  refine ⟨r,hr,⟨fun i => (hm i).trans (by decide),m₁.trans h₁.symm,m₂.trans h₂.symm,
    ?_,?_,?_⟩,by rw [hv]⟩
  all_goals simp only [h₃,h₄,h₅]; apply Sel.mult_zero; intro i; have := hm i; omega

end
end Halfspace.Two.Trees
