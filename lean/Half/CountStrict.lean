import Half.CountFourth

/-! # The strict-level drift is a difference of two tie probabilities -/
namespace Halfspace.Two.Count
open G Y Real Finset
noncomputable section
variable {h m : ℕ}

lemma step {z : ℝ} (hk : ∃ k : ℤ, z = 2*(k:ℝ)) :
    Real.sign (z+2)-Real.sign z = zeroAt (z+2)+zeroAt z := by
  obtain ⟨k,rfl⟩ := hk
  unfold zeroAt
  rcases (show k = 0 ∨ k = -1 ∨ 1 ≤ k ∨ k ≤ -2 by omega) with hk|hk|hk|hk
  · rw [hk]; norm_num [Real.sign]
  · rw [hk]; norm_num [Real.sign]
  · have hn : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 0 < 2*(k:ℝ) := by linarith
    have h2 : 0 < 2*(k:ℝ)+2 := by linarith
    rw [Real.sign_of_pos h1,Real.sign_of_pos h2,ite_eq_right h2.ne',ite_eq_right h1.ne']
    ring
  · have hn : (k:ℝ) ≤ -2 := by exact_mod_cast hk
    have h1 : 2*(k:ℝ) < 0 := by linarith
    have h2 : 2*(k:ℝ)+2 < 0 := by linarith
    rw [Real.sign_of_neg h1,Real.sign_of_neg h2,ite_eq_right h2.ne,ite_eq_right h1.ne]
    ring

lemma lattice (he : Even m) (x : Cube h) (y : Cube m) :
    ∃ k : ℤ, 2*total x+total y = 2*(k:ℝ) := by
  obtain ⟨j,rfl⟩ := he
  rw [total,total,lin_one,lin_one]
  exact ⟨2*(#{i | x i = true}:ℤ)-h+#{i | y i = true}-j,by push_cast; ring⟩

lemma heavy_sign (he : Even m) :
    mean h m (d (lift Real.sign)) = tieMass (h+1) m + tieMass h m := by
  rw [← tie_eq,← tie_eq,heavy,← add]
  apply Ex_congr
  intro x
  apply Ex_congr
  intro y
  obtain ⟨k,hk⟩ := lattice he x y
  have h1 := step ⟨k,hk⟩
  have h2 := step (z := 2*total x+total y-2) ⟨k-1,by rw [hk]; push_cast; ring⟩
  rw [sub_add_cancel] at h2
  simp only [a,d,lift]
  rw [show 2*(1+total x)+total y = 2*total x+total y+2 by ring,
    show 2*(-1+total x)+total y = 2*total x+total y-2 by ring]
  linarith only [h1,h2]

lemma light_sign (he : Even (m+1)) :
    mean h m (e (lift Real.sign)) = tieMass h (m+1) := by
  rw [← tie_eq,light]
  apply Ex_congr
  intro x
  apply Ex_congr
  intro y
  have hl := lattice he x (Fin.cons false y : Cube (m+1))
  simp only [total,lin_cons,sg,Bool.false_eq_true,ite_false,mul_neg_one] at hl
  have ht := step hl
  change Real.sign (2*total x+(-1+total y)+2)-Real.sign (2*total x+(-1+total y)) = _ at ht
  change Real.sign _-Real.sign _ = zeroAt (2*total x+(-1+total y)+2)+zeroAt (2*total x+(-1+total y)) at ht
  rw [show 2*total x+(-1+total y)+2 = 2*total x+(1+total y) by ring] at ht
  unfold b e lift
  rw [ht]

lemma off (hh : 0 < h) (he : Even m) :
    offMean h m = h*(tieMass h m+tieMass (h-1) m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [offMean,block_formula]
  change mean _ _ (fun x y => x*lift Real.sign x y) = _
  rw [first,heavy_sign he,Nat.succ_sub_one,Nat.cast_succ]

lemma strict_mean (hh : 0 < h) (hm : 0 < m) (he : Even m) :
    twoMean h m = (4*h+m : ℝ)*tieMass h m + 2*h*(tieMass (h-1) m-tieMass h m) := by
  have hx : mean h m (lift (fun t => |t|)) =
      2*offMean h m + mean h m (fun x y => y*lift Real.sign x y) := by
    rw [offMean,block_formula]
    change _ = 2*mean h m (fun x y => x*lift Real.sign x y) + _
    rw [← mul,← add]
    apply same
    intro x y
    simp only [lift]
    rw [← sign_mul_abs']
    ring
  rw [twoMean,block_formula]
  change mean h m (lift (fun t => |t|)) = _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hx,off hh he,second_first,light_sign he]
  push_cast
  ring

lemma tie_zero (he : Even m) : tieMass 0 m = pn m := by
  rw [tieMass,block_formula,ex_empty]
  have h0 : total Fin.elim0 = 0 := by simp [total,lin]
  simp only [value,h0,mul_zero,zero_add]
  simp only [total,block_zero he,Ex_card,pn]

lemma ratio_one (hm : 2 ≤ m) (he : Even m) : ratio 1 m = 2/(m:ℝ) := by
  have hx : moment 1 m 2 = tieMass 1 m := by
    rw [moment,← tie_eq]
    apply Ex_congr
    intro x
    have h1 : total x^2 = 1 := by
      simp only [total,lin,Fin.sum_univ_one,one_mul]
      cases x 0 <;> norm_num [sg]
    simp only [h1,one_mul]
  have ht := moment₂ (h := 1) (by decide) (by omega : 0 < m)
  rw [hx,Nat.cast_one,one_mul] at ht
  have hp : 0 < tieMass 1 m := tie_pos hm he
  have hn : 0 < m := by omega
  unfold ratio
  field_simp
  linarith only [ht]

end
end Halfspace.Two.Count
