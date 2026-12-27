import Half.FourLaw
import Half.LoneLaw

/-! # Strict and tie moments for four lights, even heavy count -/
namespace Halfspace.Two.FourEven
open Real Finset G Y
noncomputable section
variable {h : ℕ}

def side (s : ℝ) :=
  ((if 2+s=0 then (1:ℝ) else 0) + (if 2-s=0 then 1 else 0))/8

lemma side_mass (hh : 0 < h) (he : Even h) :
    (Ex fun x : Cube h => side (total x)) = pn h*h/(4*(h+2 : ℝ)) := by
  have ha : (Ex fun x : Cube h => if 2+total x=0 then 1 else 0) = Lone.mass h := by
    obtain ⟨k,hk⟩ := he
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [show h = r+r+2 by omega]
    exact Lone.mass_eq
  have hb : (Ex fun x : Cube h => if 2-total x=0 then 1 else 0) = Lone.mass h := by
    rw [← Ex_equiv neg]
    refine Eq.trans (Ex_congr fun x => ?_) ha
    rw [total,lin_neg,sub_neg_eq_add]
    rfl
  rw [show (Ex fun x : Cube h => side (total x)) = (Lone.mass h+Lone.mass h)/8 by
    simp only [side,Ex_div,Ex_add,ha,hb]]
  unfold Lone.mass
  field_simp; ring

lemma levels (he : Even h) (x : Cube h) :
    (Ex fun y : Cube 4 => |value x y|) = 2*|total x|+1.5*(if total x=0 then 1 else 0) ∧
    (Ex fun y : Cube 4 => total x*Real.sign (value x y)) = |total x| - side (total x) ∧
    (Ex fun y : Cube 4 => if value x y=0 then |total x| else 0) = side (total x) := by
  unfold value side
  rw [FourOdd.four_total (fun j => |2*total x+j|),
    FourOdd.four_total (fun j => total x*Real.sign (2*total x+j)),
    FourOdd.four_total (fun j => if 2*total x+j=0 then |total x| else 0)]
  rcases Lights.even_gap he x with hx|hx
  · rw [hx]; norm_num [Real.sign]
  rcases le_abs.mp hx with hx|hx
  · rcases hx.eq_or_lt with h|h
    · rw [← h]; norm_num [Real.sign]
    have hg (a : ℝ) (ha : -4 ≤ a) : 0 < 2*total x+a := by linarith
    have hz (a : ℝ) (ha : -4 ≤ a) : 2*total x+a ≠ 0 := (hg a ha).ne'
    simp only [abs_of_pos (by linarith : 0 < total x),ite_eq_right (by linarith : total x ≠ 0),
      ite_eq_right (by linarith : 2+total x ≠ 0),ite_eq_right (by linarith : 2-total x ≠ 0),
      abs_of_pos (hg 4 (by norm_num)),abs_of_pos (hg (-4) (by norm_num)),
      abs_of_pos (hg 2 (by norm_num)),abs_of_pos (hg (-2) (by norm_num)),
      abs_of_pos (hg 0 (by norm_num)),Real.sign_of_pos (hg 4 (by norm_num)),
      Real.sign_of_pos (hg (-4) (by norm_num)),Real.sign_of_pos (hg 2 (by norm_num)),
      Real.sign_of_pos (hg (-2) (by norm_num)),Real.sign_of_pos (hg 0 (by norm_num)),
      ite_eq_right (hz 4 (by norm_num)),ite_eq_right (hz (-4) (by norm_num)),
      ite_eq_right (hz 2 (by norm_num)),ite_eq_right (hz (-2) (by norm_num)),
      ite_eq_right (hz 0 (by norm_num))]
    exact ⟨by ring,by ring,by ring⟩
  · rcases hx.eq_or_lt with h|h
    · rw [show total x = -2 by linarith]; norm_num [Real.sign]
    have hg (a : ℝ) (ha : a ≤ 4) : 2*total x+a < 0 := by linarith
    have hz (a : ℝ) (ha : a ≤ 4) : 2*total x+a ≠ 0 := (hg a ha).ne
    simp only [abs_of_neg (by linarith : total x < 0),ite_eq_right (by linarith : total x ≠ 0),
      ite_eq_right (by linarith : 2+total x ≠ 0),ite_eq_right (by linarith : 2-total x ≠ 0),
      abs_of_neg (hg 4 (by norm_num)),abs_of_neg (hg (-4) (by norm_num)),
      abs_of_neg (hg 2 (by norm_num)),abs_of_neg (hg (-2) (by norm_num)),
      abs_of_neg (hg 0 (by norm_num)),Real.sign_of_neg (hg 4 (by norm_num)),
      Real.sign_of_neg (hg (-4) (by norm_num)),Real.sign_of_neg (hg 2 (by norm_num)),
      Real.sign_of_neg (hg (-2) (by norm_num)),Real.sign_of_neg (hg 0 (by norm_num)),
      ite_eq_right (hz 4 (by norm_num)),ite_eq_right (hz (-4) (by norm_num)),
      ite_eq_right (hz 2 (by norm_num)),ite_eq_right (hz (-2) (by norm_num)),
      ite_eq_right (hz 0 (by norm_num))]
    exact ⟨by ring,by ring,by ring⟩

lemma moments (hh : 0 < h) (he : Even h) :
    twoMean h 4 = (2*h+1.5)*pn h ∧
    offMean h 4 = h*pn h-pn h*h/(4*(h+2 : ℝ)) ∧
    tieFirst h 4 = pn h*h/(4*(h+2 : ℝ)) := by
  have hf : (Ex fun x : Cube h => |total x|) = h * pn h := by
    have hl := flat_moment (q := 0) hh he
    rw [Ex_join (finSumFinEquiv : Fin h ⊕ Fin 0 ≃ _)] at hl
    simpa only [lin_flat,Ex_const,total] using hl
  have ht : (Ex fun x : Cube h => if total x = 0 then 1 else 0) = pn h := by
    simp only [total,block_zero he,Ex_card,pn]
  rw [twoMean,offMean,tieFirst,block_formula,block_formula,block_formula]
  simp only [fun x => (levels he x).1,fun x => (levels he x).2.1,fun x => (levels he x).2.2,
    Ex_add,Ex_mul_left,Ex_sub,hf,ht,side_mass hh he]
  exact ⟨by ring,by trivial,by trivial⟩

end
end Halfspace.Two.FourEven
