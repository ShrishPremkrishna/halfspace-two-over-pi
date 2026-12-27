import Half.FourLaw

/-! # The two strict moments for four lights, odd heavy count -/
namespace Halfspace.Two.FourOdd
open Real Finset G Y
noncomputable section
variable {h : ℕ}

def edge (s : ℝ) := ((if 1+s=0 then (1:ℝ) else 0) + (if -1+s=0 then 1 else 0))/2

lemma edge_mass (he : Odd h) : (Ex fun x : Cube h => edge (total x)) = pn (h+1) := by
  have he' : Even (h+1) := by obtain ⟨m,rfl⟩ := he; exact ⟨m+1,by omega⟩
  have ht : (Ex fun x : Cube (h+1) => if total x = 0 then 1 else 0) = pn (h+1) := by
    simp only [total,block_zero he',Ex_card,pn]
  rw [Ex_succ] at ht
  simp only [edge,total,lin_cons,sg,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_neg_one,Fin.tail_def,Ex_div,Ex_add] at ht ⊢
  exact ht

lemma edge_delta (he : Odd h) (x : Cube h) :
    (Ex fun y : Cube 4 => |value x y|) =
      (Ex fun y : Cube 2 => |value x y|) + edge (total x)/2 ∧
    (Ex fun y : Cube 4 => total x * Real.sign (value x y)) =
      (Ex fun y : Cube 2 => total x * Real.sign (value x y)) - edge (total x)/4 := by
  unfold value edge
  rw [four_total (fun j => |2*total x+j|),four_total (fun j => total x * Real.sign (2*total x+j)),
    Lights.pair_law (fun _ => 0) (fun j _ => |2*total x+j|),
    Lights.pair_law (fun _ => 0) (fun j _ => total x * Real.sign (2*total x+j))]
  rcases odd_values he x with hx|hx|hx|hx
  · rw [hx]; norm_num [Real.sign]
  · rw [hx]; norm_num [Real.sign]
  · simp only [ite_eq_right (by linarith : 1+total x ≠ 0),ite_eq_right (by linarith : -1+total x ≠ 0),
      abs_of_pos (by linarith : 0 < 2*total x+4),
      abs_of_pos (by linarith : 0 < 2*total x+ -4),
      abs_of_pos (by linarith : 0 < 2*total x+2),
      abs_of_pos (by linarith : 0 < 2*total x+ -2),
      abs_of_pos (by linarith : 0 < 2*total x+0),
      Real.sign_of_pos (by linarith : 0 < 2*total x+4),
      Real.sign_of_pos (by linarith : 0 < 2*total x+ -4),
      Real.sign_of_pos (by linarith : 0 < 2*total x+2),
      Real.sign_of_pos (by linarith : 0 < 2*total x+ -2),
      Real.sign_of_pos (by linarith : 0 < 2*total x+0)]
    constructor <;> ring
  · simp only [ite_eq_right (by linarith : 1+total x ≠ 0),ite_eq_right (by linarith : -1+total x ≠ 0),
      abs_of_neg (by linarith : 2*total x+4 < 0),
      abs_of_neg (by linarith : 2*total x+ -4 < 0),
      abs_of_neg (by linarith : 2*total x+2 < 0),
      abs_of_neg (by linarith : 2*total x+ -2 < 0),
      abs_of_neg (by linarith : 2*total x+0 < 0),
      Real.sign_of_neg (by linarith : 2*total x+4 < 0),
      Real.sign_of_neg (by linarith : 2*total x+ -4 < 0),
      Real.sign_of_neg (by linarith : 2*total x+2 < 0),
      Real.sign_of_neg (by linarith : 2*total x+ -2 < 0),
      Real.sign_of_neg (by linarith : 2*total x+0 < 0)]
    constructor <;> ring

lemma moments (he : Odd h) :
    twoMean h 4 = (2*h+2.5)*pn (h+1) ∧ offMean h 4 = (h+0.25 : ℝ)*pn (h+1) := by
  have ht : twoMean h 4 = twoMean h 2 + pn (h+1)/2 := by
    rw [twoMean,twoMean,block_formula,block_formula,← edge_mass he,← Ex_div,← Ex_add]
    exact Ex_congr fun x => (edge_delta he x).1
  have hs : offMean h 4 = offMean h 2 - pn (h+1)/4 := by
    rw [offMean,offMean,block_formula,block_formula,← edge_mass he,← Ex_div,← Ex_sub]
    exact Ex_congr fun x => (edge_delta he x).2
  rw [ht,hs,(Lights.odd_mean he).1,(Lights.odd_mean he).2]
  constructor <;> ring

end
end Halfspace.Two.FourOdd
