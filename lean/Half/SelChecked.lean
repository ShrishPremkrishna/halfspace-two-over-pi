import Half.SelQuadrature

/-! # One checked rectangle family implies a cluster integral bound -/

namespace Halfspace.Two.Sel.Box
open Real MeasureTheory Q

def cutTest (H p : Q) (j : ℕ) :=
  let m := nat (2*j+2)
  (half.lt ((H.pow 2).mul m)) || (((p.pow 2).add ((H.pow 2).mul (m.pow 2))).lt m)

lemma cutTest_ok {H p : Q} {j : ℕ} (h : cutTest H p j = true) : Cut H.val p.val j := by
  simp only [cutTest, Bool.or_eq_true, lt_iff, val_half, val_pow, val_mul, val_add,
    val_nat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h.imp_right fun h' => by linarith

def test (B : Box) (H T L : Q) :=
  let x := B.mesh B.count
  cutTest H (L.add B.R) B.J &&
    (L.add ((nat (2*B.J)).mul H)).le x &&
    (H.mul x).lt B.U &&
    (B.high || (((nat 3).mul T).add ((nat 4).mul (H.mul x))).le ((nat 4).mul B.U))

lemma test_ok {B : Box} {H T L : Q} (ht : 0 < T.val) (h : B.test H T L = true) : B.Fits H T L := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, Q.le_iff, Q.lt_iff, Q.val_mul, Q.val_add,
    Q.val_nat, Nat.cast_mul, Nat.cast_ofNat] at h
  obtain ⟨⟨⟨hc,hw⟩,hu⟩,he⟩ := h
  have hh := cutTest_ok hc
  rw [Q.val_add] at hh
  refine ⟨hh,hw,hu,fun hf => ?_⟩
  rw [le_div_iff₀ ht]
  rcases he with h'|h'
  · simp [hf] at h'
  linarith

def check (B : Box) (H T L C : Q) (M : ℕ → Q) :=
  B.test H T L && (B.total H T M).le ((milli 797).mul C)

theorem checked {B : Box} {H T L C : Q} {M : ℕ → Q}
    {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {A : Set ℝ} {b D P : ℝ}
    (h : B.check H T L C M = true) (hv : B.Valid a k b P)
    (hc : Cluster a k T.val b D L.val H.val A) (hp : Peak a k A P) (hA : MeasurableSet A)
    (ht : 0 < T.val) (hb : 0 < b) (hb' : b ≤ H.val) (hd : L.val < D)
    (hu : ∀ i, |a i| ≤ H.val) (hm : ProjectionCap a (fun m => (M m).val)) :
    multiplier B.high (b*score a k) * (∫ z in A, tailAt a T.val b z) ≤ kappa*C.val := by
  obtain ⟨hf,hcost⟩ := Bool.and_eq_true_iff.mp h
  have hfit := test_ok ht hf
  have hi : IntegrableOn (tailAt a T.val b) A :=
    (tail_int a ht hb (L.nonneg.trans_lt hd)).mono_set fun _ hz => (hc.piece hz).1.1.1
  have hw (z : ℝ) (hz : (B.count:ℝ)*B.step.val < |z-score a k|) :
      A.indicator (tailAt a T.val b) z = 0 := by
    refine Set.indicator_of_notMem (fun ha => hz.not_ge ?_) _
    rw [← mesh_val]
    exact (hc.window H.nonneg hu hd L.nonneg hv.hi hfit.1 ha).1.trans hfit.2.1
  have he := reflected_sum (hi.integrable_indicator hA) B.step.nonneg hw
    (rectangle hfit hv hc hp ht hb hb' hd hu hm)
  rw [integral_indicator hA] at he
  have he' : multiplier B.high (b*score a k) * (∫ z in A, tailAt a T.val b z) ≤
      (B.total H T M).val := by
    rw [total_val]
    exact he.trans_eq (by norm_num)
  rw [Q.le_iff, val_mul, val_milli] at hcost
  refine he'.trans (hcost.trans (mul_le_mul_of_nonneg_right ?_ C.nonneg))
  norm_num
  linarith [kappa_lower]

end Halfspace.Two.Sel.Box
