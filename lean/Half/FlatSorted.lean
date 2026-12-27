import Half.FlatLarge
import Half.FlatFour
import Half.YcSort

/-! # Stability of the first n coordinates of a sorted unit normal -/
namespace Halfspace.G
open Real Finset
noncomputable section
variable {n q : ℕ} {a v : Fin (n+q) → ℝ} {τ μ : ℝ}

/-- In the orthogonal decomposition of the normalized form, divide out the
positive coefficient of the block before testing changes of sign. -/
lemma flat_deficit (hn : 0 < n) (he : Even n) (ha : Bad 0.63662 a) (hw : W a ≤ 2/π)
    (hp : 0 < dot a (flat n q))
    (hcap : (n:ℝ)^2 ≤ dot a (flat n q)^2 * (n + 0.714^2))
    (ht : 0 < τ) (hv : dot v v = 1) (ho : dot (flat n q) v = 0)
    (heq : a = (dot a (flat n q) / n) • flat n q + τ • v)
    (hu : (dot a (flat n q) / n)^2 * n + τ^2 = 1)
    (hμ : 0.714 ≤ μ) (target : 2/π < Y.pn n^2 * (n + μ^2)) :
    Y.Deficit (front n v) (back n v) μ := by
  let α := dot a (flat n q) / n
  have hα : 0 < α := by unfold α; positivity
  have hd : τ/α ≤ 0.714 := by
    rw [div_le_iff₀ hα]
    apply le_of_sq_le_sq _ (by positivity)
    have h : 1 ≤ α^2*((n:ℝ)+0.714^2) := by
      unfold α
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact hcap
    change α^2*n + τ^2 = 1 at hu
    linarith
  have hscale : a = α • (flat n q + (τ/α) • v) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hα.ne']
    exact heq
  rw [dot_split] at hv
  rw [dot_flat] at ho
  apply Y.deficit_of_failure hn he ho hv (div_pos ht hα) hd hμ target
  · rw [Y.append_parts]
    intro x hx
    apply ha.free x
    rw [hscale,lin_smul,hx,mul_zero]
  · rw [Y.append_parts,← W_smul _ hα,← hscale]
    exact hw

lemma four_shape714 {v : Fin (4+q) → ℝ} (hv : dot v v = 1) (ho : dot (flat 4 q) v = 0)
    (h : Antitone (front 4 v)) (hm : Y.Deficit (front 4 v) (back 4 v) 0.726) :
    1 < fstSum v - sndSum v ∧ 1 - (fstSum v - sndSum v)^2 / 4 < 0.2^2 := by
  let z := front 4 v
  let s := z 0 + z 1 - z 2 - z 3
  let x := z 0 + z 2 - z 1 - z 3
  let y := z 0 + z 3 - z 1 - z 2
  have h0 : fstSum v - sndSum v = s := by unfold s z fstSum sndSum; ring
  rw [h0]
  have h1 : z 1 ≤ z 0 := h (by decide : (0:Fin 4) ≤ 1)
  have h2 : z 2 ≤ z 1 := h (by decide : (1:Fin 4) ≤ 2)
  have h3 : z 3 ≤ z 2 := h (by decide : (2:Fin 4) ≤ 3)
  refine four_scalar714 hm s x y (by rw [abs_le]; unfold x s; constructor <;> linarith)
    (by rw [abs_le]; unfold y s; constructor <;> linarith) ?_ ?_
  · rw [dot_flat] at ho
    rw [dot_split, dot_self_eq] at hv
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero] at ho hv
    change z 0 + (z 1 + (z 2 + z 3)) = 0 at ho
    change z 0^2 + (z 1^2 + (z 2^2 + z 3^2)) + dot (back 4 v) (back 4 v) = 1 at hv
    unfold s x y
    linarith [congrArg (fun t => t^2) ho]
  · have hh := flat_slope (by decide) (by decide) ho
    rw [slope_four ho] at hh
    norm_num [Y.pn, Nat.choose] at hh
    unfold s x y z
    linarith only [hh,hm.mean]

lemma four_case714 {a : Fin (4+q) → ℝ} (ha : Bad 0.63662 a)
    (hw : W a ≤ 2/π) (hp : 0 < dot a (flat 4 q))
    (hcap : (4:ℝ)^2 ≤ dot a (flat 4 q)^2 * (4+0.714^2)) : False := by
  have he : Even 4 := by decide
  obtain ⟨l,v,hl0,hv,ho,heq,hu⟩ := perpendicular ha.unit ha.free (flat_norm 4 q)
    (by norm_num) (flat_zero he)
  have htarget : 2/π < Y.pn 4^2 * ((4:ℕ) + (0.726:ℝ)^2) := by
    apply lt_of_le_of_lt (show 2 / π ≤ (2 : ℝ)/3.14159265 from
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20]))
    norm_num [Y.pn, Nat.choose]
  have hm := flat_deficit (by decide) he ha hw hp (by norm_num at hcap ⊢; exact hcap)
    hl0 hv ho heq hu (by norm_num) htarget
  norm_num at hu
  have hl : 1.81 ≤ dot a (flat 4 q) := by nlinarith
  have hfront (i : Fin 4) :
      front 4 a i = dot a (flat 4 q) / 4 + l * front 4 v i := by
    have hh := congrFun heq (Fin.castAdd q i)
    simpa only [front, flat, Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, Nat.cast_ofNat] using hh
  have hsort : Antitone (front 4 v) := by
    intro i j hij
    have hh : front 4 a j ≤ front 4 a i := ha.sorted (show Fin.castAdd q i ≤ Fin.castAdd q j from hij)
    rw [hfront, hfront] at hh
    exact (mul_le_mul_iff_right₀ hl0).mp (le_of_add_le_add_left hh)
  obtain ⟨h1,h2⟩ := four_shape714 hv ho hsort hm
  let p := fstSum a
  let r := sndSum a
  let s := fstSum v - sndSum v
  have he1 : p+r = dot a (flat 4 q) := by
    rw [dot_comm, dot_flat, ← head_front, ← both_head]
  have he2 : p-r = l*s := by
    unfold p r s fstSum sndSum
    rw [hfront, hfront, hfront, hfront]
    ring
  rw [← he1] at hl hu
  change 1 < s at h1
  change 1 - s^2/4 < 0.2^2 at h2
  have hg : (p^2+r^2)/2 ≤ 1 := pair_energy ha (by omega) (fst_head a).symm (both_head a).symm
  have hsmall : l ≤ 0.426 := by nlinarith
  have hdiff : l < p-r := by nlinarith
  have hd : p-r ≤ 2*l := by nlinarith
  let t := √(1-(p^2+r^2)/2)
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = 1-(p^2+r^2)/2 := sq_sqrt (by linarith)
  have ht3 : t^2 < (0.2*l)^2 := by
    linarith [congrArg (fun x => x^2) he2, mul_lt_mul_of_pos_left h2 (by positivity : 0 < l^2)]
  have ht1 : t < 0.2*l := lt_of_pow_lt_pow_left₀ 2 (by positivity) ht3
  exact joint_test ha (by norm_num) (p := p) (r := r) rfl rfl (by linarith) (by linarith) ht0 ht2

theorem sorted_flat (hn : 0 < n) (he : Even n) (ha : Bad 0.63662 a) (hw : W a ≤ 2/π)
    (hp : 0 < dot a (flat n q))
    (hcap : (n:ℝ)^2 ≤ dot a (flat n q)^2 * (n + 0.714^2)) : False := by
  obtain ⟨m,hm⟩ := he.two_dvd
  rcases (show n = 2 ∨ n = 4 ∨ (n = 6 ∨ n = 8 ∨ n = 10) ∨ 12 ≤ n by omega) with h|h|h|h
  · subst h
    have h1 : √0.63662 ≤ (1.24:ℝ)/2 + 0.37*√(1-1.24^2/2) := by
      have h2 : 0.4808 ≤ √(1-(1.24:ℝ)^2/2) := le_sqrt_of_sq_le (by norm_num)
      linarith [show √0.63662 ≤ 0.79789 from sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩]
    have h2 := pair_case ha (by norm_num) (by norm_num) h1
    norm_num at hcap
    nlinarith
  · subst h
    exact four_case714 ha hw hp (by norm_num at hcap ⊢; exact hcap)
  · have hc : ∃ M A H R e L, Y.SmallCase n M A H R e L := by
      rcases h with rfl|rfl|rfl
      · exact ⟨_,_,_,_,_,_,Y.SmallCase.six⟩
      · exact ⟨_,_,_,_,_,_,Y.SmallCase.eight⟩
      · exact ⟨_,_,_,_,_,_,Y.SmallCase.ten⟩
    obtain ⟨M,A,H,R,e,L,c⟩ := hc
    obtain ⟨l,v,hl,hv,ho,heq,hu⟩ := perpendicular ha.unit ha.free (flat_norm n q)
      (by positivity) (flat_zero he)
    have ht : 0.714 ≤ (M:ℝ)/100000 := by cases c <;> norm_num
    have hb := flat_deficit hn he ha hw hp hcap hl hv ho heq hu ht c.target
    exact c.impossible hb.center hb.unit hb
  obtain ⟨l,v,hl,hv,ho,heq,hu⟩ := perpendicular ha.unit ha.free (flat_norm n q)
    (by positivity) (flat_zero he)
  have hb := flat_deficit hn he ha hw hp hcap hl hv ho heq hu
    (le_sqrt_of_sq_le (by norm_num)) (Y.large_target h he)
  exact hb.large_false h he

end
end Halfspace.G
