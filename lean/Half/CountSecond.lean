import Half.CountDiff

/-! # Tie probability and conditional second moment -/
namespace Halfspace.Two.Count
open G Y Real Finset
noncomputable section
variable {h m : ℕ}

def zeroAt (z : ℝ) : ℝ := if z = 0 then 1 else 0
def moment (h m j : ℕ) := mean h m (fun x y => x^j*lift zeroAt x y)

lemma tie_eq (h m : ℕ) : mean h m (lift zeroAt) = tieMass h m := by
  rw [tieMass,block_formula]
  rfl

lemma tie_pos (hm : 2 ≤ m) (he : Even m) : 0 < tieMass h m := by
  obtain ⟨x,hx⟩ := total_exists (Nat.div_le_self h 2)
  obtain ⟨y,hy⟩ := total_exists (show m/2+h%2 ≤ m by omega)
  have ht : value x y = 0 := by
    rw [value,hx,hy,Nat.cast_add]
    have ha : 2*((h/2:ℕ):ℝ) + (h%2:ℕ) = h := by exact_mod_cast (show 2*(h/2)+h%2=h by omega)
    have hb : 2*((m/2:ℕ):ℝ) = m := by exact_mod_cast Nat.mul_div_cancel' he.two_dvd
    linarith
  rw [tieMass,block_formula,Ex]
  apply div_pos _ (by positivity)
  refine sum_pos' (fun i _ => Ex_nonneg fun j => by split <;> norm_num) ⟨x,mem_univ _,?_⟩
  rw [Ex]
  apply div_pos _ (by positivity)
  exact sum_pos' (fun _ _ => by split <;> norm_num) ⟨y,mem_univ _,by simp [ht]⟩

lemma moment₂ (hh : 0 < h) (hm : 0 < m) :
    moment h m 2 = h*(m:ℝ)/2*(tieMass (h-1) m - tieMass h m) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hp (x y : ℝ) : x*(y*lift zeroAt x y) = -2*(x^2*lift zeroAt x y) := by
    unfold lift zeroAt
    split_ifs with hs
    · rw [show y = -2*x by linarith]; ring
    · ring
  have hx := cross (h := h) (m := m) zeroAt
  simp only [hp,mul,tie_eq] at hx
  rw [moment,Nat.succ_sub_one]
  push_cast
  linarith only [hx]

lemma recurrence (h : ℕ) (hm : 0 < m) :
    ((m:ℝ)/2+(h+2))*tieMass (h+2) m = (m:ℝ)/2*tieMass (h+1) m+(h+1:ℝ)*tieMass h m := by
  have ht := moment₂ (h := h+2) (by omega) hm
  rw [moment,square,tie_eq,tie_eq,show h+2-1=h+1 by omega] at ht
  push_cast at ht
  apply mul_left_cancel₀ (show (h:ℝ)+2 ≠ 0 by positivity)
  linarith only [ht]

def ratio (h m : ℕ) := tieMass (h-1) m/tieMass h m-1

lemma ratio_step (h : ℕ) (hm : 2 ≤ m) (he : Even m) :
    ratio (h+2) m = (1-(h+1:ℝ)*ratio (h+1) m) /
      ((m:ℝ)/2+(h+1)+(h+1:ℝ)*ratio (h+1) m) := by
  have h0 : 0 < tieMass h m := tie_pos hm he
  have h1 : 0 < tieMass (h+1) m := tie_pos hm he
  have h2 : 0 < tieMass (h+2) m := tie_pos hm he
  have hrec := recurrence h (by omega : 0 < m)
  rw [ratio,ratio,show h+2-1=h+1 by omega,show h+1-1=h by omega]
  have hp : 0 < (m:ℝ)/2+(h+1)+(h+1:ℝ)*(tieMass h m/tieMass (h+1) m-1) := by
    rw [mul_sub,mul_one,← add_sub_assoc,add_right_comm,add_sub_cancel_right]
    positivity
  rw [eq_div_iff hp.ne']
  field_simp
  linarith only [congrArg (fun z => z*tieMass (h+1) m) hrec]

end
end Halfspace.Two.Count
