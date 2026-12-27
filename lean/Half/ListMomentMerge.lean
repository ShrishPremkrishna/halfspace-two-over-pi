import Half.ListMerge

/-! # Conditional moment bounds for each possible pair cancellation -/
namespace Halfspace.Two.Test
open Real Finset
variable {n : ℕ} {w : Fin n → ℕ} {g m : Groups} {b : Fin n → ℝ} {x y z : ℕ}

lemma ordered_data (hb : IsPair b) (w : Fin n → ℕ) :
    ∃ q : PairData b, w q.j ≤ w q.i := by
  obtain ⟨q⟩ := pair_data hb
  rcases le_total (w q.j) (w q.i) with h|h
  · exact ⟨q,h⟩
  refine ⟨⟨q.j,q.i,q.t,q.s,q.ne.symm,q.right,q.left,?_⟩,h⟩
  exact q.eq.trans (by funext i; rw [add_comm])

def changeCheck (g m : Groups) (x y z : ℕ) : Bool :=
  let l := ((expand g).erase x).erase y
  if y = 0 then decide (m = g) else
  decide ((expand g).Perm (x::y::l) ∧ (expand m).Perm (if z = 0 then l else z::l))

def PairData.combined (a : PairData b) (w : Fin n → ℕ) : ℕ :=
  if a.s = a.t then w a.i - w a.j else w a.i + w a.j

lemma PairData.combined_sq (a : PairData b) (ho : w a.j ≤ w a.i) :
    dot (vec (block w)) b ^ 2 =
      2*((w a.i:ℝ)^2+(w a.j:ℝ)^2) - (a.combined w:ℝ)^2 := by
  have h : dot (vec (block w)) b = (w a.i:ℝ)*a.s + (w a.j:ℝ)*a.t := by
    conv_lhs => rw [a.eq]
    simp [dot,mul_add,sum_add_distrib,vec,block]
  rw [h]
  rcases a.left with h|h <;> rcases a.right with h'|h' <;>
    simp [combined,h,h',Nat.cast_sub ho] <;> ring

lemma changed_match (hw : Matches w g) (a : PairData b) (ho : w a.j ≤ w a.i)
    (hc : changeCheck g m (w a.i) (w a.j) (a.combined w) = true) :
    ∃ u, a.merge (block w) = block u ∧ Matches u m := by
  unfold changeCheck at hc
  dsimp only at hc
  split at hc
  · rename_i hy
    obtain rfl := of_decide_eq_true hc
    refine ⟨w,?_,hw⟩
    funext l
    simp [PairData.merge,block,hy]
  obtain ⟨hp,hm⟩ := of_decide_eq_true hc
  refine ⟨_,?_,update_labels hw hp hm a.ne rfl rfl⟩
  funext l
  by_cases hi : l = a.i
  · subst l
    rcases a.left with h|h <;> rcases a.right with h'|h' <;>
      simp [PairData.merge,PairData.combined,a.ne,block,h,h',Nat.cast_sub ho]
  by_cases hj : l = a.j
  · subst l
    rcases a.right with h|h <;> simp [PairData.merge,block,h,hi]
  simp [PairData.merge,block,hi,hj]

structure MomentCert where
  groups : Groups
  scale : ℤ
  height : ℤ
  target : ℤ
  weights : Overrides

def MomentCert.plan (c : MomentCert) : Plan := ⟨c.scale,0,c.height,c.target,0⟩

def MomentCert.check (c : MomentCert) : Bool :=
  decide (0 ≤ c.target) &&
  momentCheck c.groups c.plan (pilot c.groups c.plan) (prices c.weights)

variable {c : MomentCert} {u : Fin n → ℝ}

lemma moment_cancel (hw : Matches w g) (a : PairData b) (ho : w a.j ≤ w a.i)
    (hc : changeCheck g c.groups (w a.i) (w a.j) (a.combined w) = true)
    (ht : c.check = true) :
    0 < prob (a.merge (block w)) ∧
    prob (a.merge (block w)) = (count c.groups : ℝ) / (2 ^ size c.groups) ∧
    ∀ u, dot (vec (block w)) u = 0 → dot u u = 1 →
      dot (direction (block w) b) u = 0 → 0 < length (block w) b →
      normFactor (block w)*prob (a.merge (block w)) * ((c.target:ℝ)/c.scale) / 2 ≤
        cancellation (block w) (direction (block w) b) u := by
  obtain ⟨w',he,hw'⟩ := changed_match hw a ho hc
  obtain ⟨_,hm⟩ := Bool.and_eq_true_iff.mp ht
  have hv := valid hw' (Bool.and_eq_true_iff.mp hm).1
  have hp : 0 < prob (a.merge (block w)) := by rw [he]; exact hv.prob_pos
  have hd : 0 < mass (a.merge (block w)) := by rw [he]; exact hv.mass_pos
  refine ⟨hp,by rw [he]; exact hw'.prob_eq hv.even,?_⟩
  intro u hu hu' hperp hn
  obtain ⟨v,hv',hv'',hb⟩ := a.remainder hd hu hu' (direction_orth hn hu hperp)
  have h : (c.target:ℝ)/c.scale ≤ absMean (a.merge (block w)) v := by
    rw [he] at hv' ⊢
    simpa [MomentCert.plan,Plan.y,Plan.u] using (checked_moment hw' hm hv' hv'').le
  rw [absMean,cond,le_div_iff₀ hp] at h
  have hh := h.trans (le_of_mul_le_mul_left hb (norm_pos hd))
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply le_of_mul_le_mul_left _ (norm_pos hd)
  have hg := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (norm_pos hd).le (show 0 ≤ normFactor (block w) from sqrt_nonneg _))
  have he' := a.cancellation_eq hn u
  unfold tied at he'
  linarith only [hg,he']

end Halfspace.Two.Test
