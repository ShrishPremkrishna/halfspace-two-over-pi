import Half.CountLower

/-! # Rational threshold at the test radius 1 / √2 -/
namespace Halfspace.Two.Count
open G Y Real
noncomputable section

def loss (h d : ℝ) := 1-3*h/((d-1)*(d-3))
def target (h d : ℝ) := (d+1/2+1/(16*d+8))/loss h d

lemma loss_pos {h d : ℝ} (hh : 2 ≤ h) (hd : 4*h+6 ≤ d) : 0 < loss h d := by
  rw [loss,sub_pos,div_lt_iff₀ (mul_pos (by linarith) (by linarith))]
  nlinarith [sq_nonneg (d-14)]

lemma target_upper {h m : ℕ} (hh : 2 ≤ h) (hm : 6 ≤ m) (he : Even m) :
    let d := 4*(h:ℝ)+m
    √((d+1/2)*(2/π)) < tieMass h m * target h d := by
  intro d
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have h6 : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 4*h+6 ≤ d := by unfold d; linarith
  have hp := loss_pos h2 hd
  have hn : 0 < d := by linarith
  have hs : Even (4*h+m) := (show Even (4*h) by exact ⟨2*h,by omega⟩).add he
  have hw := pn_wallis hs (by omega)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hw
  have hu := mul_le_mul_of_nonneg_left hw (show 0 ≤ d+1/2 by positivity)
  have hc : (d+1/2)*(d+1/2+1/(8*d+4)) < (d+1/2+1/(16*d+8))^2 := by
    rw [show 1/(8*d+4)=2*(1/(16*d+8)) by field_simp; ring]
    linarith only [show 0 < (1/(16*d+8))^2 by positivity]
  have hc' := mul_lt_mul_of_pos_right hc (pow_pos (pn_pos (4*h+m)) 2)
  have ht : √((d+1/2)*(2/π)) < (d+1/2+1/(16*d+8))*pn (4*h+m) := by
    rw [sqrt_lt' (by have := pn_pos (4*h+m); positivity),mul_pow]
    rw [← mul_assoc] at hu
    exact hu.trans_lt hc'
  apply ht.trans_le
  rw [target,← mul_div_assoc,le_div_iff₀ hp,mul_assoc,mul_comm (tieMass h m)]
  exact mul_le_mul_of_nonneg_left (tie_lower hh hm he) (by positivity)

lemma mean_eq {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m) (he : Even m) :
    twoMean h m = tieMass h m * (4*h+m+2*h*ratio h m) := by
  rw [strict_mean hh (by omega) he,ratio]
  have ht : 0 < tieMass h m := tie_pos hm he
  field_simp

lemma drift_eq {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m) (he : Even m) :
    offMean h m - 2*h*twoMean h m/(4*(h:ℝ)+m) =
    tieMass h m*ratio h m*(h*m/(4*(h:ℝ)+m)) := by
  rw [off hh he,mean_eq hh hm he,ratio]
  have ht : 0 < tieMass h m := tie_pos hm he
  field_simp; ring

lemma win {h m : ℕ} (hh : 2 ≤ h) (hm : 6 ≤ m) (he : Even m)
    (hs : SlopeBound h m (√2*(tieMass h m*target h (4*h+m) - twoMean h m))) :
    MixedWin h m := by
  apply mixed_radial (by omega) (by omega) (t := 1/√2) _ hs
  · rw [div_pow,one_pow,sq_sqrt (by norm_num),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    linarith only [target_upper hh hm he]
  · apply (twoRadius_le _).trans
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num

end
end Halfspace.Two.Count
