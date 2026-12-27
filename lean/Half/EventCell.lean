import Half.EventData
import Half.EventSplit

/-! # Soundness of the cell prices -/
namespace Halfspace.Two.Event.Plan
open Real Finset G
noncomputable section
variable {i j k q : ℕ} {p : Plan} {V : Vec i j k q}

abbrev H (i j k q : ℕ) := grp i j k q 1 2 3

lemma decompose (hp : p.valid i j k = true) (hw : dot V V ≤ 0.7^2)
    (hf : Strict (H i j k q + V)) : Nonempty (Split (H i j k q) (p.S i j k q) V) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,_,_,_,_,ho,_⟩ := hp
  obtain ⟨x,hx⟩ := fits_total hx
  obtain ⟨y,hy⟩ := fits_total hy
  obtain ⟨z,hz⟩ := fits_total hz
  have h : (i:ℝ)*p.u+2*(j*(p.v:ℝ))+3*(k*(p.w:ℝ)) = 0 := by exact_mod_cast ho
  apply Event.split (by rw [grp_dot,one_mul]; exact h) hw
  intro a d e he he'
  apply hf (sample x y z (fun _ => true))
  rw [grp_dot] at he
  rw [he',lin_add,H,lin_grp,lin_grp,hx,hy,hz,one_mul,h,he,add_zero]

private lemma total_mul {x : Cube i} {X : ℚ} (hx : total x = X) :
    (i:ℝ)*(X/i : ℚ) = X := by
  by_cases h : i = 0
  · subst i
    have h0 : (X:ℝ) = 0 := by rw [← hx]; simp [total,lin]
    simp [h0]
  push_cast
  field_simp

lemma charge_bound (s : Split (H i j k q) (p.S i j k q) V)
    {x : Cube i} {y : Cube j} {z : Cube k} {X Y Z : ℚ}
    (hx : total x = X) (hy : total y = Y) (hz : total z = Z) :
    0 ≤ (p.Q i j k X Y Z : ℝ) ∧
    (s.a*X+s.d*Y+s.e*Z)^2 ≤ dot (grp i j k q s.a s.d s.e) (grp i j k q s.a s.d s.e) *
      (p.Q i j k X Y Z : ℝ) := by
  let m : ℝ := ↑(p.proj X Y Z / p.L i j k)
  let U := grp i j k q (↑(X/i : ℚ)) (↑(Y/j : ℚ)) (↑(Z/k : ℚ)) - m • p.S i j k q
  have hn : dot U U = (p.Q i j k X Y Z : ℝ) := by
    unfold U S m
    rw [grp_sub,grp_dot,Q]
    push_cast
    rfl
  rw [← hn]
  refine ⟨dot_self_nonneg _,?_⟩
  have h := dot_cs (grp i j k q s.a s.d s.e) U
  unfold U at h
  rw [dot_sub_right,dot_smul_right,s.omitted,mul_zero,sub_zero,grp_dot,total_mul hx,
    total_mul hy,total_mul hz] at h
  exact h

private lemma charge_le {H R t g : ℚ} (ht : 0 < t) (hg : t*g ≤ 1) :
    (t:ℝ)*(charge H R t g : ℝ) ≤ 1 := by
  unfold charge
  split
  · push_cast; have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    rw [mul_one_div,div_self ht'.ne']
  · exact_mod_cast hg

private lemma main_law {X Y Z : ℚ} (h : p.main i j k X Y Z = true)
    (a b c : ℝ) :
    |a*X+b*Y+c*Z| = |a*((i:ℝ)*p.u)+b*((j:ℝ)*p.v)+c*((k:ℝ)*p.w)| := by
  rcases of_decide_eq_true h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · push_cast; rfl
  · push_cast; rw [mul_neg,mul_neg,mul_neg,← neg_add,← neg_add,abs_neg]

set_option maxHeartbeats 900000 in
lemma cell (hp : p.valid i j k = true) (s : Split (H i j k q) (p.S i j k q) V)
    {x : Cube i} {y : Cube j} {z : Cube k} {X Y Z : ℚ}
    (hx : total x = X) (hy : total y = Y) (hz : total z = Z) :
    (p.price i j k X Y Z).atReal s.c ≤ s.N.draw x y z (fun a =>
      score (↑(X+2*Y+3*Z)) (s.a*X+s.d*Y+s.e*Z) s.b p.t (s.c*p.proj X Y Z+a)) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,ht,hg,hr,hr',ho,hY,hD,hC⟩ := hp
  have ht' : 0 < (p.t:ℝ) := by exact_mod_cast ht
  let A := X+2*Y+3*Z
  let R := p.Q i j k X Y Z
  let g := charge A R p.t p.g
  unfold price
  dsimp only
  split
  · rename_i hm
    have hh : (A:ℝ) = 0 := by
      apply abs_eq_zero.mp
      unfold A
      push_cast
      have hh' := main_law hm 1 2 3
      simp only [one_mul] at hh'
      rw [hh',show (i:ℝ)*p.u+2*(j*(p.v:ℝ))+3*(k*(p.w:ℝ)) = 0 by exact_mod_cast ho,abs_zero]
    have he : s.a*X+s.d*Y+s.e*Z = 0 := by
      apply abs_eq_zero.mp
      rw [main_law hm,← grp_dot (q := q)]
      exact congrArg abs s.omitted |>.trans abs_zero
    have hF : (p.proj X Y Z : ℝ)^2 = (p.L i j k : ℝ)^2 := by
      rw [← sq_abs,← sq_abs (p.L i j k : ℝ),proj,L]
      push_cast
      exact congrArg (· ^ 2) (main_law hm p.u p.v p.w)
    have hx' := main_law hm 1 0 0
    have hy' := main_law hm 0 1 0
    have hz' := main_law hm 0 0 1
    simp only [one_mul,zero_mul,zero_add,add_zero] at hx' hy' hz'
    have hn := s.norm
    rw [normS] at hn
    change _ ≤ s.N.draw x y z (fun a => score (A:ℝ) _ _ _ _)
    rw [hh,he]
    refine le_trans ?_ (s.N.primary x y z s.pos ht'.le (by exact_mod_cast hr)
      (by exact_mod_cast hr') (fits_rate h₁ (hx ▸ hx')) (fits_rate h₂ (hy ▸ hy'))
      (fits_rate h₃ (hz ▸ hz')) hF hn (Y := (p.Y:ℝ)) (D := (p.D:ℝ))
      (by exact_mod_cast hY) (by exact_mod_cast hD) (by exact_mod_cast hC))
    simp only [Line.atReal]; push_cast; exact le_of_eq (by ring)
  split
  · rename_i h
    obtain ⟨hA,hR⟩ := h
    have ha : (A:ℝ) ≠ 0 := by exact_mod_cast hA
    have hR' : 49*((R:ℝ)+((g:ℝ)*(A:ℝ))^2) ≤ 100*(A:ℝ)^2 := by exact_mod_cast hR
    obtain ⟨h0,he⟩ := charge_bound s hx hy hz
    have hs := safe (dot_self_nonneg _) h0 he s.budget
      (g := (g:ℝ)) (H := (A:ℝ)) (by linarith only [hR'])
    have hsig : ((if A < 0 then -1 else 1 : ℚ) : ℝ) = Real.sign A := by
      rcases lt_or_gt_of_ne hA with h|h
      · rw [ite_eq_left h,sign_of_neg (by exact_mod_cast h : (A:ℝ)<0)]; norm_num
      · rw [ite_eq_right h.not_gt,sign_of_pos (by exact_mod_cast h : 0<(A:ℝ))]; norm_num
    refine le_trans (s.N.affine x y z _ ((p.t:ℝ)*Real.sign A)).symm.le ?_
    apply s.N.mono
    intro a
    refine le_trans ?_ (switched s.pos ht'.le (charge_le ht hg) ha hs (s.c*p.proj X Y Z+a))
    change Line.atReal ⟨(2*(p.t*g)-1)*|A|,p.t*(if A<0 then -1 else 1)*p.proj X Y Z,0⟩ _ + _ ≤ _
    simp only [Line.atReal,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_one,
      Rat.cast_zero,Rat.cast_abs,hsig]
    exact le_of_eq (by ring)
  · refine le_trans ?_ (s.N.fallback x y z s.pos ht'.le)
    simp only [Line.atReal]
    push_cast
    rw [abs_mul]
    exact le_of_eq (by ring)

end
end Halfspace.Two.Event.Plan
