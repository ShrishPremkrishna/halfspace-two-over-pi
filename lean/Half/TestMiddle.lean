import Half.TestDouble
import Half.TestUniform

/-! # Two-frequency reduction for the intermediate range -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ} {R Q J K y : ℝ}

def sixthError (k : Fin n → ℤ) := ∑ i, vec k i ^ 2 * (vec k i ^ 2-1)^2

lemma double_shift (hd : 0 < mass k) (hr : 0 ≤ R)
    (hp : 1-0.5*R/mass k-0.00002 ≤ normFactor k * prob k)
    (hj : shifted k v 0.6 ≤ J) (hk : shifted k v 2.05 ≤ K)
    (hy : 0.519*y ≤ 1.2-J-0.2*K) :
    y-1.16*R/mass k-0.00005 ≤ tied k (fun x => |lin v x|) := by
  have he := tied_mono (k := k) fun x _ => double_minorant (lin v x)
  rw [tied_add,tied_sub,tied_mul,tied_sub,tied_mul] at he
  change normFactor k * prob k - shifted k v 0.6 + 0.2*(normFactor k * prob k -
    shifted k v 2.05) ≤ 0.519 * tied k (fun x => |lin v x|) at he
  simp only [mul_div_assoc] at hp ⊢
  linarith only [he,hp,hj,hk,hy,div_nonneg hr hd.le]

structure MiddleBounds (k : Fin n → ℤ) (R Q : ℝ) : Prop where
  mean : mass k-0.251+0.0814*(R-1)-0.0002 ≤ normFactor k * F (vec k)
  lower : 1-0.5*R/mass k-0.00002 ≤ normFactor k * prob k
  drift : ∀ v, dot (vec k) v = 0 → dot v v = 1 →
    |normFactor k * Test.drift k v| ≤ 0.365*√Q/mass k+0.0006

theorem middle_test (hd : 162 ≤ mass k) (hl : 2.1 ≤ R) (hr : R ≤ 4.2)
    (hb : MiddleBounds k R Q)
    (hj : ∀ v, dot (vec k) v = 0 → dot v v = 1 → shifted k v 0.6 ≤ J)
    (hk : ∀ v, dot (vec k) v = 0 → dot v v = 1 → shifted k v 2.05 ≤ K)
    (hy : 0.519*y ≤ 1.2-J-0.2*K)
    (hs : (0.710-y)*mass k + 0.365*√Q + 5 < 0.116*((R-1)*mass k)) :
    Stable k 0.70 := by
  have hp : 0 < mass k := by linarith
  have hn := norm_pos hp
  let Y := (y-1.16*R/mass k-0.00005-(0.365*√Q/mass k+0.0006))/normFactor k
  refine radial (Y := Y) hp (by norm_num) le_rfl ?_ ?_ ?_
  · intro h
    have hm := hb.lower
    rw [prob_zero h,mul_zero] at hm
    have hx : 0.5*R/mass k ≤ 0.1 := (div_le_iff₀ hp).mpr (by linarith)
    linarith only [hx,hm]
  · apply lt_of_mul_lt_mul_left _ hn.le
    apply lt_of_le_of_lt (target_upper hp _)
    rw [mul_add,mul_left_comm (normFactor k) _ Y]
    unfold Y
    rw [mul_div_cancel₀ _ hn.ne']
    have he : 0.710-y + 0.365*√Q/mass k + 5/mass k < 0.116*(R-1) := by
      field_simp
      linarith only [hs]
    have ht : 1.16*R/mass k ≤ 5/mass k := div_le_div_of_nonneg_right (by linarith) hp.le
    linarith only [hb.mean,he,ht,hl]
  intro v ho hv
  have he := double_shift hp (by linarith : 0 ≤ R) hb.lower (hj v ho hv) (hk v ho hv) hy
  unfold tied at he
  unfold Y
  rw [div_le_iff₀ hn]
  linarith only [he,(abs_le.mp (hb.drift v ho hv)).1]

end
end Halfspace.Two.Test
