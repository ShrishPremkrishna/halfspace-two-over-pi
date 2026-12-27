import Half.SelExpUp

/-! # Arithmetic for the pointwise certificate -/

namespace Halfspace.Two.Sel.Q
open Real

def root (m : ℕ) := milli (Nat.sqrt (m*1000000))
def half := milli 500

lemma val_half : half.val = 1/2 := by norm_num [half,val_milli]

lemma root_bounds {m : ℕ} (hm : 0 < m) : 0 < (root m).val ∧ (root m).val^2 ≤ m := by
  have h := Nat.sqrt_le' (m*1000000)
  have hp := Nat.sqrt_pos.mpr (show 0 < m*1000000 by positivity)
  rw [root, val_milli]
  refine ⟨by positivity, ?_⟩
  rw [div_pow, div_le_iff₀ (by positivity)]
  norm_num
  exact_mod_cast h

def top (m : ℕ) (M R q y : Q) : Q :=
  let t := M.minQ y
  let d := (M.mul y).div (nat m)
  let e := (((nat 2).mul t).mul y).sub (t.pow 2)
  ((q.add d).minQ ((R.div (root m)).add d)).minQ (half.add (e.div (nat (2*m))))

lemma top_ge (m : ℕ) (M R q y : Q) :
    ceiling m M.val (root m).val R.val q.val y.val ≤ (top m M R q y).val := by
  simp only [ceiling, top, val_min, val_add, val_div, val_sub, val_pow, val_mul, val_half,
    val_nat, Nat.cast_mul, Nat.cast_ofNat]
  exact min_le_min le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_left _ _)
    (by positivity)))

def changeUp (m : ℕ) (M r R q x y : Q) : Q :=
  let u := top m M R q y
  if u.le half then nat 0 else
    let g := gaussUp ((nat m).mul (u.pow 2)) ((r.pow 2).add (x.pow 2))
    let f := (nat 1).minQ ((micro 3141600).mul (u.sub half))
    g.mul (f.pow m)

lemma changeUp_sound {m : ℕ} (hm : 0 < m) (M r R q x y : Q) {v : ℝ}
    (hv : (changeUp m M r R q x y).val ≤ v) :
    MoveBound m M.val r.val R.val q.val x.val y.val v := by
  refine ⟨(root m).val, (top m M R q y).val, (root_bounds hm).1, (root_bounds hm).2,
    top_ge _ _ _ _ _, ?_⟩
  unfold changeUp at hv
  dsimp only at hv
  split at hv
  next h => exact Or.inl (by rwa [le_iff,val_half] at h)
  next h =>
    right
    rw [le_iff, val_half, not_le] at h
    refine le_trans ?_ hv
    rw [val_mul, val_pow, val_min, val_nat, Nat.cast_one, val_mul, val_micro, val_sub, val_half,
      max_eq_left (sub_nonneg.mpr h.le)]
    unfold switchDrop
    refine mul_le_mul ?_ (pow_le_pow_left₀ (le_min zero_le_one
      (mul_nonneg pi_pos.le (sub_nonneg.mpr h.le))) ?_ _)
      (pow_nonneg (le_min zero_le_one (mul_nonneg pi_pos.le (sub_nonneg.mpr h.le))) _)
      (nonneg _)
    · refine le_trans (drop_anti ?_) (gaussUp_ge _ _)
      simp only [val_add,val_mul,val_nat,val_pow,le_refl]
    · refine min_le_min le_rfl (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h.le))
      push_cast
      linarith [pi_lt_d4]

def changesUp (M : ℕ → Q) (r R q x y : Q) : ℕ → Q
  | 0 => nat 0
  | j+1 => let m := 2*(j+1)
           (changesUp M r R q x y j).maxQ (changeUp m (M m) r R q x y)

lemma changesUp_ge (M : ℕ → Q) (r R q x y : Q) {i j : ℕ} (hi : 0 < i) (hj : i ≤ j) :
    (changeUp (2*i) (M (2*i)) r R q x y).val ≤ (changesUp M r R q x y j).val := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [changesUp, val_max]
    rcases hj.eq_or_lt with h|h
    · rw [h]; exact le_max_right _ _
    exact le_max_of_le_left (ih (by omega))

def homeUp (H r p x y : Q) : Q :=
  let d := p.sub (H.mul y)
  let e := ((r.pow 2).add (x.pow 2)).add ((milli 3289).mul (d.pow 4))
  gaussUp (nat 0) (e.add ((milli 8650).mul (d.pow 6)))

def windowUp (H r x : Q) (J : ℕ) : Q :=
  let d := x.sub ((nat (2*J)).mul H)
  gaussUp (nat 0) ((r.pow 2).add (d.pow 2))

def sliceUp (H r R p q x y : Q) (J : ℕ) (M : ℕ → Q) :=
  (windowUp H r x J).minQ ((homeUp H r p x y).maxQ (changesUp M r R q x y J))

lemma homeUp_ge (H r p x y : Q) :
    homeDrop r.val x.val (p.val-H.val*y.val) ≤ (homeUp H r p x y).val := by
  unfold homeDrop homeUp
  refine le_trans (drop_anti ?_) (gaussUp_ge _ _)
  norm_num [val_add, val_pow, val_sub, val_mul, val_milli, val_nat]

lemma windowUp_ge (H r x : Q) (J : ℕ) :
    dropCost (r.val^2+(max (x.val-2*J*H.val) 0)^2) ≤ (windowUp H r x J).val := by
  unfold windowUp
  refine le_trans (drop_anti ?_) (gaussUp_ge _ _)
  simp only [val_add, val_pow, val_sub, val_mul, val_nat, Nat.cast_zero, Nat.cast_mul,
    Nat.cast_ofNat, sub_zero, le_refl]

theorem sliceUp_sound (H r R p q x y : Q) (J : ℕ) (M : ℕ → Q) :
    SliceBound H.val r.val R.val p.val q.val x.val y.val (sliceUp H r R p q x y J M).val J
      (fun m => (M m).val) := by
  rw [sliceUp, val_min, val_max]
  rcases le_total (windowUp H r x J).val
      (max (homeUp H r p x y).val (changesUp M r R q x y J).val) with h|h
  · rw [min_eq_left h]
    exact Or.inl (windowUp_ge H r x J)
  rw [min_eq_right h]
  refine Or.inr ⟨(homeUp_ge H r p x y).trans (le_max_left _ _), fun j hj he =>
    changeUp_sound (by positivity) _ _ _ _ _ _ ?_⟩
  exact (changesUp_ge M r R q x y hj he).trans (le_max_right _ _)

end Halfspace.Two.Sel.Q
