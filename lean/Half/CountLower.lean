import Half.CountTail

/-! # A second difference bound for the tie probability -/
namespace Halfspace.Two.Count.Kernel
open Y
noncomputable section

lemma first_diff {a : ℕ} (ha : 4 ≤ a) (n : ℕ) :
    coeff a 2 (n+1) ≤ coeff (a+2*n+2) 2 0 - coeff (a+2*n) 4 0 := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,ss a 2 0]
    linarith
  | succ n ih =>
    have hp := nonneg ha (n+1)
    rw [ss a 2 (n+1)] at hp
    rw [show a+2*(n+1)=a+2+2*n by omega]
    exact le_trans (sub_nonneg.mp hp) (ih (by omega))

lemma start (a : ℕ) :
    coeff a 0 2 = coeff (a+4) 0 0 - 2*coeff (a+2) 2 0 + coeff a 4 0 := by
  rw [ss a 2 0,ss (a+2) 0 0,ss a 0 1]; ring

lemma interior {a : ℕ} (ha : 4 ≤ a) (n : ℕ) :
    coeff (a+2*n+4) 0 0 - (n+2:ℝ)*coeff (a+2*n+2) 2 0 +
      (n+1:ℝ)*coeff (a+2*n) 4 0 ≤ coeff a 0 (n+2) := by
  induction n generalizing a with
  | zero => simp [start]
  | succ n ih =>
    rw [show a+2*(n+1)=a+2+2*n by omega,Nat.cast_succ]
    have hd := first_diff ha (n+1)
    rw [show a+2*(n+1)=a+2+2*n by omega] at hd
    have hi := ih (a := a+2) (by omega)
    have hs := ss a 0 (n+2)
    linarith only [hs,hi,hd]

lemma ends {a : ℕ} (ha : 3 ≤ a) (n : ℕ) :
    0 ≤ (n+2:ℝ)*coeff (a+2+2*n) 4 0 + coeff a 4 (n+1) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rcases Nat.even_or_odd n with ⟨r,hr⟩|⟨r,hr⟩
    · rw [show 3+2+2*n = 4*(r+1)+1 by omega,show n=2*r by omega,exceptional]
      have hp := pay (r := r+1) (by omega)
      push_cast at hp ⊢
      linarith only [hp]
    · rw [s 3 3,c 3 3,show n+1+1=2*(r+1)+1 by omega,diag_odd,
        show n+1=2*(r+1) by omega,diag₃]
      have ht := central_pos (r+1)
      have hn := nonneg (show 4 ≤ 3+2+2*n by omega) 0
      rw [show ∀ x : ℝ, x - (x+0)/2 = x/2 by intro x; ring]
      positivity
  · exact add_nonneg (mul_nonneg (by positivity) (nonneg (by omega) _)) (nonneg h _)

lemma lower {a : ℕ} (ha : 3 ≤ a) (n : ℕ) :
    coeff (a+2*n+4) 0 0 - (n+2:ℝ)*coeff (a+2*n+2) 2 0 ≤ coeff a 0 (n+2) := by
  cases n with
  | zero =>
    have hn : 0 ≤ coeff a 4 0 := by rw [edge₄]; have := central_pos a; positivity
    simp only [Nat.mul_zero,Nat.add_zero,Nat.cast_zero,zero_add,start]
    linarith
  | succ n =>
    rw [show a+2*(n+1)=a+2+2*n by omega,Nat.cast_succ]
    have hi := interior (show 4 ≤ a+2 by omega) n
    have hd := first_diff (show 4 ≤ a+2 by omega) n
    have hs := ss a 0 (n+2)
    have ht := ss a 2 (n+1)
    linarith only [hs,ht,hi,hd,ends ha n]

end
end Halfspace.Two.Count.Kernel

namespace Halfspace.Two.Count
open G Y Kernel
noncomputable section

lemma edge_ratio (k : ℕ) :
    coeff k 2 0 = 3*tie (k+2) / ((2*k+3)*(2*k+1)) := by
  rw [edge₂,tie_succ,tie_succ]
  push_cast
  field_simp
  ring

theorem tie_lower {h m : ℕ} (hh : 2 ≤ h) (hm : 6 ≤ m) (he : Even m) :
    let d := 4*(h:ℝ)+m
    pn (4*h+m)*(1-3*h/((d-1)*(d-3))) ≤ tieMass h m := by
  intro d
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨a,ha⟩ := he.two_dvd
  have hne : h=n+2 := by omega
  clear hn
  subst h m
  have hl := lower (show 3 ≤ a by omega) n
  rw [base,edge_ratio,coeff] at hl
  rw [show 4*(n+2)+2*a=2*(a+2*n+4) by omega,pn_even]
  apply le_trans _ hl
  dsimp [d]
  push_cast
  rw [show 4*((n:ℝ)+2)+2*a-1=2*(a+2*n+2)+3 by ring,
      show 4*((n:ℝ)+2)+2*a-3=2*(a+2*n+2)+1 by ring]
  exact le_of_eq (by ring)

end
end Halfspace.Two.Count
