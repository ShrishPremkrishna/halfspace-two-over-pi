import Half.LightWin

/-! # Conditioning on four light signs -/
namespace Halfspace.Two.FourOdd
open Real Finset G Y
noncomputable section
variable {h q : ℕ}

def shift (u : Fin 4 → ℝ) (i : Fin 4) := (∑ j, u j)-2*u i

lemma four_law (u : Fin 4 → ℝ) (f : ℝ → ℝ → ℝ) :
    (Ex fun y => f (total y) (lin u y)) =
    (f 4 (∑ j, u j) + f (-4) (-(∑ j, u j)) +
     (∑ i, (f 2 (shift u i)+f (-2) (-(shift u i)))) +
     (∑ i : Fin 3, (f 0 (u i.succ - (shift u 0 - u i.succ)) +
       f 0 (-(u i.succ - (shift u 0 - u i.succ))))))/16 := by
  simp only [Ex_succ,ex_empty,total,lin,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    shift,univ_eq_empty,sum_empty]
  norm_num [sg]
  ring_nf

lemma four_total (f : ℝ → ℝ) :
    (Ex fun y : Cube 4 => f (total y)) =
    (f 4 + f (-4) + 4*(f 2+f (-2)) + 6*f 0)/16 := by
  rw [four_law (fun _ => 0) (fun j _ => f j)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma odd_values (he : Odd h) (x : Cube h) :
    total x = 1 ∨ total x = -1 ∨ 3 ≤ total x ∨ total x ≤ -3 := by
  obtain ⟨j,rfl⟩ := he
  rw [total,lin_one]
  push_cast
  set c := #{i | x i = true}
  rcases (show c = j+1 ∨ c = j ∨ j+2 ≤ c ∨ c+1 ≤ j by omega) with hc|hc|hc|hc
  · left; rw [hc]; push_cast; ring
  · right; left; rw [hc]; ring
  · have h1 : (j:ℝ)+2 ≤ c := by exact_mod_cast hc
    right; right; left; linarith
  · have h1 : (c:ℝ)+1 ≤ j := by exact_mod_cast hc
    right; right; right; linarith

lemma odd_ties (he : Odd h) (v : Fin h → ℝ) (u : Fin 4 → ℝ) (b : Fin q → ℝ) :
    tieAbs v u b = (∑ i, tieAbs v (fun _ : Fin 2 => shift u i/2) b)/4 := by
  have hs : ∀ i, (fun _ : Fin 2 => shift u i/2) 0 +
      (fun _ : Fin 2 => shift u i/2) 1 = shift u i := fun _ => by ring
  unfold tieAbs value
  rw [← Ex_sum,← Ex_div]
  apply Ex_congr
  intro x
  let f := fun j z => if 2*total x+j=0 then shifted b (lin v x+z) else 0
  have h0 (z) : f 0 z = 0 := by
    unfold f; rw [ite_eq_right (by rcases odd_values he x with h|h|h|h <;> linarith)]
  have hp (z) : f 4 z = 0 := by
    unfold f; rw [ite_eq_right (by rcases odd_values he x with h|h|h|h <;> linarith)]
  have hm (z) : f (-4) z = 0 := by
    unfold f; rw [ite_eq_right (by rcases odd_values he x with h|h|h|h <;> linarith)]
  change (Ex fun y => f (total y) (lin u y)) =
    (∑ i, Ex fun y => f (total y) (lin (fun _ : Fin 2 => shift u i/2) y))/4
  simp only [four_law u f,fun i => Lights.pair_law (fun _ => shift u i/2) f,
    h0,hp,hm,hs,add_zero,zero_add,sum_const_zero,zero_div,← sum_div]
  ring

end
end Halfspace.Two.FourOdd
