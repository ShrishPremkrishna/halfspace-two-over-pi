import Half.SelReflect

/-! # Upper sums of rectangular costs for a fixed peak interval -/

namespace Halfspace.Two.Sel
open Real MeasureTheory

structure Box where
  r : Q
  R : Q
  p : Q
  q : Q
  U : Q
  step : Q
  J : ℕ
  count : ℕ
  high : Bool

namespace Box

def mesh (b : Box) (i : ℕ) := (Q.nat i).mul b.step

def height (b : Box) (H : Q) (M : ℕ → Q) (i : ℕ) :=
  Q.sliceUp H b.r b.R b.p b.q (b.mesh i) (b.mesh (i+1)) b.J M

def charge (b : Box) (H T : Q) (M : ℕ → Q) (i : ℕ) :=
  let v := b.height H M i
  let w := Q.pricePair b.high T b.U (H.mul (b.mesh (i+1)))
  (w.mul v).up 1000000000

def total (b : Box) (H T : Q) (M : ℕ → Q) :=
  let s := ((List.range b.count).map (b.charge H T M)).sum
  b.step.mul ⟨s,1000000000,by decide⟩

def Fits (b : Box) (H T L : Q) : Prop :=
  Cut H.val (L.val+b.R.val) b.J ∧
  L.val + 2*b.J*H.val ≤ (b.mesh b.count).val ∧
  H.val*(b.mesh b.count).val < b.U.val ∧
  (b.high = false → 3/4 ≤ (b.U.val-H.val*(b.mesh b.count).val)/T.val)

lemma mesh_val (b : Box) (i : ℕ) : (b.mesh i).val = i*b.step.val := by
  rw [mesh,Q.val_mul,Q.val_nat]

lemma total_val (b : Box) (H T : Q) (M : ℕ → Q) :
    (b.total H T M).val =
      b.step.val * (((List.range b.count).map (b.charge H T M)).sum:ℝ)/1000000000 := by
  unfold total
  rw [Q.val_mul,mul_div_assoc]
  simp only [Q.val, Nat.cast_ofNat]

variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {A : Set ℝ} {b D P : ℝ}
  {H T L : Q} {M : ℕ → Q} {B : Box}

structure Valid (B : Box) (a : Fin n → ℝ) (k : Fin n → ℤ) (b P : ℝ) : Prop where
  lo : B.r.val ≤ radius a k
  hi : radius a k ≤ B.R.val
  left : B.p.val ≤ P
  right : P ≤ B.q.val
  start : B.U.val ≤ b*score a k

lemma rectangle (hf : B.Fits H T L) (hv : B.Valid a k b P)
    (hc : Cluster a k T.val b D L.val H.val A) (hp : Peak a k A P)
    (ht : 0 < T.val) (hb : 0 < b) (hb' : b ≤ H.val) (hd : L.val < D)
    (hu : ∀ i, |a i| ≤ H.val) (hm : ProjectionCap a (fun m => (M m).val))
    (i : ℕ) (hi : i < B.count) (x : ℝ) (hx : x ∈ Set.Icc ((i:ℝ)*B.step.val) ((i+1)*B.step.val)) :
    multiplier B.high (b*score a k) * both (A.indicator (tailAt a T.val b)) (score a k) x ≤
      (B.charge H T M i:ℝ)/1000000000 := by
  have h₁ : (B.mesh i).val ≤ x := by rw [mesh_val]; exact hx.1
  have h₂ : x ≤ (B.mesh (i+1)).val := by rw [mesh_val,Nat.cast_add,Nat.cast_one]; exact hx.2
  have h₀ := (B.mesh i).nonneg.trans h₁
  have h₃ : (H.mul (B.mesh (i+1))).val ≤ H.val*(B.mesh B.count).val := by
    rw [Q.val_mul, mesh_val,mesh_val]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hi) B.step.nonneg) H.nonneg
  have he := h₃.trans_lt hf.2.2.1
  have hx' : b*x ≤ (H.mul (B.mesh (i+1))).val := by
    rw [Q.val_mul]; exact mul_le_mul hb' h₂ h₀ H.nonneg
  have hs (z : ℝ) (hz : |z-score a k| = x) :
      A.indicator (tailAt a T.val b) z ≤ kernel weight T.val (b*z) * (B.height H M i).val := by
    by_cases ha : z ∈ A
    · rw [Set.indicator_of_mem ha, tailAt, max_eq_left (hc.piece ha).1.2.le]
      refine mul_le_mul_of_nonneg_left ?_ (kernel_nonneg _ _)
      exact (Q.sliceUp_sound _ _ _ _ _ _ _ _ M).sound hc ha hf.1 hp hv.left hv.right H.nonneg
        hu hd L.nonneg hm B.r.nonneg hv.lo hv.hi (B.mesh i).nonneg (hz.symm ▸ h₁) (hz.symm ▸ h₂)
    rw [Set.indicator_of_notMem ha]
    exact mul_nonneg (kernel_nonneg _ _) (Q.nonneg _)
  have hminus := hs (score a k-x) (by simp [abs_of_nonneg h₀])
  have hplus := hs (score a k+x) (by simp [abs_of_nonneg h₀])
  have hsum := add_le_add hminus hplus
  rw [← add_mul, mul_sub b, mul_add b] at hsum
  have hw := Q.pricePair_ge (high := B.high) ht hv.start (mul_nonneg hb.le h₀) hx' he
    (fun h => (hf.2.2.2 h).trans (div_le_div_of_nonneg_right (sub_le_sub le_rfl h₃) ht.le))
  refine (mul_le_mul_of_nonneg_left hsum (multiplier_nonneg _ _)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hw (Q.nonneg _)).trans ?_
  rw [← Q.val_mul]
  unfold charge
  exact Q.up_bound _ (by decide : 0 < 1000000000)

end Box
end Halfspace.Two.Sel
