import Half.TwoTilt
import Half.MatrixFar
import Half.MatrixFinite

/-! # The scalar comparisons for two twos -/
namespace Halfspace.Two.Form
open Halfspace.G Sample Real Lean.Grind.CommRing Halfspace.Two.Poly Halfspace.Two.Count

section Generic
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] (l : ℕ → R) (M h p q : R)

/-- A cell minus (k-n)/(100 d). -/
def numerG (d td tn dn pn pd un um j : R) (k n : ℕ) : R :=
  l 100*d*numer l h p q d td tn dn pn pd un um j+l n*(l 960*td*(d+l 6)^3*(pd*um)*q)-
    l k*(l 960*td*(d+l 6)^3*(pd*um)*q)

/-- The ten lower bounds, the light denominator and the two tilt comparisons. -/
def numsP (i : ℕ) : R :=
  let d := vd l M h
  let td := vloss l h d
  let tn := vtop l d
  let c := numerG l h p q d td tn (l 240)
  let n := l 2*M-l 1
  let s := h-l 1
  let a := va l M h p q
  let b := vb M h p q
  let w := vw l M h p
  let tilt (u v : ℕ) := l 100000000*l 4*(M+l 2)*((d*td-tn)*q+l 4*p*td)+
    td*(l u*l 1000000)*(l 2*M*p*(M+l 4)-l 4*(M+l 2)*p)+
    td*(l 4714*l v)*(l 2*(M+l 2))*(l 2*q-M*p)
  match i with
  | 0 => c (l 2*a) n (vaa l M h p q) (l 3*M*n*(l 2*M-l 3)) (l 0) 45 0
  | 1 => c (l 2*b) s (l 4*q-l 3*M*p) (l 1) (l 0) 90 0
  | 2 => c (l 2*w) (l 1) ((M+l 2*h)^2*vS l M h p q) (l 3*M*h) (l 2) 0 34
  | 3 => c (l 2*q) (l 1) q (l 1) (l 0) 55 0
  | 4 => c (a*s+b*n) (n*s) (vab l M h p q) (l 3) (l 0) 55 0
  | 5 => c (a+w*n) n (vaw l M h p q) (l 9*M*(M-l 1)*vgl l M h p q) (l 1) 0 8
  | 6 => c (a+n*q) n a (l 1) (l 0) 70 0
  | 7 => c (b+w*s) s w (l 1) (l 1) 200 0
  | 8 => c (b+s*q) s b (l 1) (l 0) 120 0
  | 9 => c (w+q) (l 1) w (l 1) (l 1) 60 0
  | 10 => vgl l M h p q-l 1
  | 11 => tilt 65 7599
  | _ => tilt 85 5267
def pP := M-l 1
def qP := M^2+M+l 1
end Generic

noncomputable section
def exprP (M : Expr) (i : ℕ) : Expr :=
  let p := @pP Expr ⟨Expr.sub⟩ Expr.natCast M
  let q := @qP Expr ⟨Expr.add⟩ ⟨Expr.pow⟩ Expr.natCast M
  @numsP Expr ⟨Expr.add⟩ ⟨Expr.sub⟩ ⟨Expr.mul⟩ ⟨Expr.pow⟩ Expr.natCast M (.natCast 2) p q i

set_option maxRecDepth 100000 in
theorem pair_signs : ((List.range 13).all fun i => Poly.check (exprP (var 30 0) i)) = true := by
  decide +kernel

variable {M p q : ℝ}

lemma cell_lower {h d td tn dn pn pd un um j P u L : ℝ} (k n : ℕ) (hL : L = ((k:ℝ)-n)/100) (hd : 0 < d) (ht : 0 < td)
    (hq : 0 < q) (hp : 0 < pd) (hu : 0 < um) (hP : P = pn/(pd*q)) (hU : u = un/(pd*um*q))
    (hn : 0 ≤ numerG c h p q d td tn dn pn pd un um j k n) :
    L ≤ d*cell (d+2*h*(p/q)-tn/td) (1+6/d) (dn/240*(p/q)) P u j := by
  have he : 1+6/d = (d+6)/d := by field_simp
  have h6 : d+6 ≠ 0 := by positivity
  rw [hL,← sub_nonneg]
  have ht : d*cell (d+2*h*(p/q)-tn/td) (1+6/d) (dn/240*(p/q)) P u j-((k:ℝ)-n)/100 =
      numerG c h p q d td tn dn pn pd un um j k n/(100*(960*td*(d+6)^3*(pd*um)*q)) := by
    rw [he,hP,hU]
    simp only [cell,numerG,numer,c]
    push_cast
    field_simp
    ring
  rw [ht]
  exact div_nonneg hn (by positivity)

lemma bb_two {h : ℝ} (he : h = 2) (hq : 0 < q) (hS : vS c M h p q = 6*p) :
    (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).bb = (4*q-3*M*p)/((h-1)*1*q) := by
  subst he
  rw [hS]
  have hq' := hq.ne'
  simp only [upperQ,qb,heavy_d,gg,dg,dj,pr]
  norm_num
  field_simp
  ring

lemma bw_two {h : ℝ} (he : h = 2) (hM : 3 ≤ M) (hq : 0 < q) (hS : vS c M h p q = 6*p) :
    (upperQ h (2*M) (h*M*p/q) (h*M*vS c M h p q/(3*q))).bw = vw c M h p/((h-1)*1*q) := by
  subst he
  rw [hS]
  have hq' := hq.ne'
  have hM' : M ≠ 0 := by linarith
  simp only [upperQ,qb,qw,heavy_m,mx,pr,ratioC,vw,c]
  norm_num
  field_simp
  ring

/-- Weak lower bounds suffice when the group energy is truncated. -/
lemma pair_form {E : Quad ℝ} {d : ℝ} (hd : 0 < d) (h1 : 0.45 ≤ d*E.aa) (h2 : 0.9 ≤ d*E.bb)
    (h3 : -0.34 ≤ d*E.ww) (h4 : 0.55 ≤ d*E.ff) (h5 : 0.55 ≤ d*E.ab) (h6 : -0.08 ≤ d*E.aw)
    (h7 : 0.7 ≤ d*E.af) (h8 : 2 ≤ d*E.bw) (h9 : 1.2 ≤ d*E.bf) (h10 : 0.6 ≤ d*E.wf)
    {A B W F : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W) (hF : 0 ≤ F) (hs : A+B+W+F = 1)
    (hc : W ≤ 169/400) : 0 ≤ E.form A B W F := by
  apply nonneg_of_mul_nonneg_right (a := d) _ hd
  have k1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg A)
  have k2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg B)
  have k3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg W)
  have k4 := mul_le_mul_of_nonneg_right h4 (sq_nonneg F)
  have k5 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hA hB)
  have k6 := mul_le_mul_of_nonneg_right h6 (mul_nonneg hA hW)
  have k7 := mul_le_mul_of_nonneg_right h7 (mul_nonneg hA hF)
  have k8 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hB hW)
  have k9 := mul_le_mul_of_nonneg_right h9 (mul_nonneg hB hF)
  have k10 := mul_le_mul_of_nonneg_right h10 (mul_nonneg hW hF)
  have hr : W ≤ 0.74*(A+B+F) := by linarith
  have r1 := mul_le_mul_of_nonneg_left hr hW
  have r2 := mul_le_mul_of_nonneg_left hr hA
  unfold Quad.form
  linarith only [k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,r1,r2,sq_nonneg A,sq_nonneg B,sq_nonneg F,
    mul_nonneg hA hB,mul_nonneg hA hF,mul_nonneg hB hF,mul_nonneg hB hW,mul_nonneg hW hF]

theorem pair_far {m : ℕ} (hm : 60 ≤ m) (he : Even m) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 0.7) :
    MixedAt 2 m r := by
  have hm0 : (60:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨M,hMd⟩ : ∃ M : ℝ, M = (m:ℝ)/2 := ⟨_,rfl⟩
  have hM : 30 ≤ M := by linarith
  have h3 : 3 ≤ M := by linarith
  have hmM : (m:ℝ) = 2*M := by linarith
  obtain ⟨h,hh⟩ : ∃ h : ℝ, h = 2 := ⟨_,rfl⟩
  have h2 : 2 ≤ h := hh.ge
  obtain ⟨p,hp⟩ : ∃ p : ℝ, p = M-1 := ⟨_,rfl⟩
  obtain ⟨q,hqd⟩ : ∃ q : ℝ, q = M^2+M+1 := ⟨_,rfl⟩
  have hq : 0 < q := by rw [hqd]; positivity
  have hx : Count.ratio 2 m = p/q := by
    have := Box.two he (show 2 ≤ m by omega)
    dsimp only at this
    rw [this,hp,hqd,hMd]
  have hS : vS c M h p q = 6*p := by
    rw [hp,hqd,hh]; simp only [vS,c]; push_cast; ring
  have hn (i : ℕ) (hi : i < 13) : 0 ≤ numsP c M h p q i := by
    have ht := sound _ (List.all_eq_true.mp pair_signs i (List.mem_range.mpr hi))
      (shift (M-30) 0) (shift_nn (by linarith) le_rfl)
    have hc : (exprP (var 30 0) i).denoteF (shift (M-30) 0) =
        numsP c (((30:ℕ):ℝ)+(M-30)) ((2:ℕ):ℝ) (pP c (((30:ℕ):ℝ)+(M-30)))
          (qP c (((30:ℕ):ℝ)+(M-30))) i := by
      interval_cases i <;> rfl
    rw [hc,show ((30:ℕ):ℝ)+(M-30) = M by push_cast; ring] at ht
    rwa [hh,hp,hqd,show M-1 = pP c M by simp [pP,c],show M^2+M+1 = qP c M by simp [qP,c]]
  have hd : 4*h+2*M = 2*(M+2*h) := by ring
  have hd' : 4*h+6 ≤ 2*(M+2*h) := by linarith
  have hl := loss_nn hd' h2
  have hdp : 0 < 2*(M+2*h) := by linarith
  have gl : 0 < vgl c M h p q := by
    have ht := hn 10 (by norm_num)
    change 0 ≤ vgl c M h p q-c 1 at ht
    simp only [c,Nat.cast_one] at ht ⊢
    linarith
  have n1 : 0 < 2*M-1 := by linarith
  have n3 : 0 < 2*M-3 := by linarith
  have m1 : 0 < M-1 := by linarith
  have s1 : 0 < h-1 := by linarith
  have h0 : 0 < h := by linarith
  have M0 : 0 < M := by linarith
  have hT : t₁ 2 m = h*M*p/q := by rw [t₁,hx,hmM,hh]; push_cast; ring
  have hU : t₂ 2 m = h*M*vS c M h p q/(3*q) := by
    rw [← second_eq hq.ne',t₂,secondM,hT]
    have hx' := first_eq (M := M) (h := h) (p := p) (q := q)
    rw [hx',hmM,hh]
    push_cast
    rfl
  have hZ : target 2 (8+m) = vtop c (2*(M+2*h))/vloss c h (2*(M+2*h)) := by
    rw [← target_eq hd' h2,hmM,hh]; congr 1; ring
  have eT : (1+6/(8+m):ℝ) = 1+6/(2*(M+2*h)) := by rw [hmM,hh]; congr 2; ring
  have hx0 : 0 ≤ p/q := div_nonneg (by linarith) hq.le
  have hck : Check 2 m (1+6/(8+m)) (Count.ratio 2 m) (target 2 (8+m)) (169/400) := by
    refine ⟨?_,?_,by positivity,by rw [hx]; exact hx0,?_,?_,?_⟩
    · change 0 < heavy_g ((2:ℕ):ℝ) (t₁ 2 m) (t₂ 2 m)
      rw [hT,hU,hS,hh]
      simp only [heavy_g,gg,dj,pr]
      norm_num
      rw [div_lt_iff₀ hq,hp,hqd]
      nlinarith only [hM]
    · change 0 < light_g (m:ℝ) (t₁ 2 m) (t₂ 2 m)
      rw [hT,hU,hmM,light_g_eq h3 h2 hq]
      positivity
    · have hk : ((2:ℕ):ℝ)*m/(4*(2:ℕ)+m) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; push_cast; linarith
      rw [_root_.mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)
    · have := target_upper (h := 2) le_rfl (by omega) he
      push_cast at this ⊢
      rw [show (4*2:ℝ) = 8 by norm_num] at *
      exact this
    · apply meets_of_form (by positivity)
      intro A B W F hA hB hW hF hs hcp
      rw [hT,hU,hx,hZ,eT,hmM,show ((2:ℕ):ℝ) = h by rw [hh]; rfl]
      have cl {pn pd un um j P u L : ℝ} (k n : ℕ) (hL : L = ((k:ℝ)-n)/100) :=
        @cell_lower p q h (2*(M+2*h)) (vloss c h (2*(M+2*h))) (vtop c (2*(M+2*h))) 240
          pn pd un um j P u L k n hL hdp hl hq
      rw [show (240:ℝ)/240 = 1 by norm_num,one_mul] at cl
      refine pair_form hdp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hB hW hF hs hcp <;>
        simp only [entries,qa_eq h3 h2 hq,qb_eq h3 h2 hq,qw_eq h3 h2 hq] <;> rw [hd]
      · refine cl 45 0 (by norm_num) (pn := 2*va c M h p q) n1 (by positivity) ?_
          (aa_eq h3 h2 hq) ?_
        · exact (mul_div_assoc _ _ _).symm
        · exact_mod_cast hn 0 (by norm_num)
      · refine cl 90 0 (by norm_num) (pn := 2*vb M h p q) s1 one_pos ?_
          (bb_two hh hq hS) ?_
        · exact (mul_div_assoc _ _ _).symm
        · exact_mod_cast hn 1 (by norm_num)
      · refine cl 0 34 (by norm_num) (pn := 2*vw c M h p) one_pos (by positivity) ?_
          (ww_eq h3 h2 hq) ?_
        · rw [one_mul]; exact (mul_div_assoc _ _ _).symm
        · exact_mod_cast hn 2 (by norm_num)
      · refine cl 55 0 (by norm_num) (pn := 2*q) (un := q) one_pos one_pos ?_
          (by change (1:ℝ) = _; field_simp) ?_
        · field_simp
        · exact_mod_cast hn 3 (by norm_num)
      · refine cl 55 0 (by norm_num) (pn := va c M h p q*(h-1)+vb M h p q*(2*M-1)) (mul_pos n1 s1) three_pos ?_
          (ab_eq h3 h2 hq) ?_
        · field_simp
        · exact_mod_cast hn 4 (by norm_num)
      · refine cl 0 8 (by norm_num) (pn := va c M h p q+vw c M h p*(2*M-1)) n1 (by positivity) ?_
          (aw_eq h3 h2 hq gl) ?_
        · field_simp
        · exact_mod_cast hn 5 (by norm_num)
      · refine cl 70 0 (by norm_num) (pn := va c M h p q+(2*M-1)*q) (un := va c M h p q) n1 one_pos ?_
          (by rw [mul_one]; exact qa_eq h3 h2 hq) ?_
        · field_simp
        · exact_mod_cast hn 6 (by norm_num)
      · refine cl 200 0 (by norm_num) (pn := vb M h p q+vw c M h p*(h-1)) s1 one_pos ?_
          (bw_two hh h3 hq hS) ?_
        · field_simp
        · exact_mod_cast hn 7 (by norm_num)
      · refine cl 120 0 (by norm_num) (pn := vb M h p q+(h-1)*q) (un := vb M h p q) s1 one_pos ?_
          (by rw [mul_one]; exact qb_eq h3 h2 hq) ?_
        · field_simp
        · exact_mod_cast hn 8 (by norm_num)
      · refine cl 60 0 (by norm_num) (pn := vw c M h p+q) (un := vw c M h p) one_pos one_pos ?_
          (by rw [mul_one,one_mul]; exact qw_eq h3 h2 hq) ?_
        · field_simp
        · exact_mod_cast hn 9 (by norm_num)
  have tilt (u v : ℕ) (ht : 0 ≤ (100000000*4*(M+2)*((2*(M+2*h)*vloss c h (2*(M+2*h))-
      vtop c (2*(M+2*h)))*q+4*p*vloss c h (2*(M+2*h)))+
      vloss c h (2*(M+2*h))*(u*1000000)*(2*M*p*(M+4)-4*(M+2)*p)+
      vloss c h (2*(M+2*h))*(4714*v)*(2*(M+2))*(2*q-M*p) : ℝ)) :
      vtop c (2*(M+2*h))/vloss c h (2*(M+2*h)) ≤ 8+2*M+4*(p/q)+
        (u/100:ℝ)*(2*M*p/q*(2*M+8)/(4*(2*M+4))-p/q)+0.4714*(v/10000:ℝ)*(1-2*M*p/q/4) := by
    generalize vloss c h (2*(M+2*h)) = td at *
    generalize vtop c (2*(M+2*h)) = tn at *
    rw [show 2*(M+2*h) = 8+2*M by rw [hh]; ring] at ht
    rw [← sub_nonneg]
    have he : 8+2*M+4*(p/q)+(u/100:ℝ)*(2*M*p/q*(2*M+8)/(4*(2*M+4))-p/q)+
        0.4714*(v/10000:ℝ)*(1-2*M*p/q/4)-tn/td =
        (100000000*4*(M+2)*(((8+2*M)*td-tn)*q+4*p*td)+
          td*(u*1000000)*(2*M*p*(M+4)-4*(M+2)*p)+td*(4714*v)*(2*(M+2))*(2*q-M*p))/
          (100000000*4*(M+2)*td*q) := by
      have := hl.ne'
      have := hq.ne'
      have h4 : 2*M+4 ≠ 0 := by positivity
      have h5 : M+2 ≠ 0 := by positivity
      field_simp
      ring
    rw [he]
    exact div_nonneg ht (by positivity)
  have n11 := hn 11 (by norm_num)
  have n12 := hn 12 (by norm_num)
  simp only [numsP,c,vd] at n11 n12
  have t1 := tilt 65 7599 (by simp only [c]; push_cast at n11 ⊢; exact n11)
  have t2 := tilt 85 5267 (by simp only [c]; push_cast at n12 ⊢; exact n12)
  intro q₀
  refine Pair.win (by omega) he hck hr ?_ ?_ ?_
  · rw [hZ,hT,hx,hmM,hh]; rw [hh] at t1 t2; norm_num at t1 ⊢; linarith only [t1]
  · rw [hZ,hT,hx,hmM,hh]; rw [hh] at t1 t2; norm_num at t2 ⊢; linarith only [t2]
  · have h1 : r*(1+4/(8+m)) ≤ 0.7*(1+4/68) := by
      apply mul_le_mul hr _ (by positivity) (by norm_num)
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    apply (pow_le_pow_left₀ (by positivity) h1 2).trans
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith

/-- Finite cases at two twos, with the radii of the contact table. -/
def pairRadius (m : ℕ) : ℚ := if m=6 then 3/5 else if m=8 then 27/40 else 7/10

def pairTest (m : ℕ) : Bool :=
  let i := input 2 m
  i.lower (169/400) &&
  decide (i.Z ≤ 8+m+4*i.x+65/100*(i.T*(m+8)/(4*(m+4))-i.D)+4714/10000*(7599/10000)*(1-i.T/4)) &&
  decide (i.Z ≤ 8+m+4*i.x+85/100*(i.T*(m+8)/(4*(m+4))-i.D)+4714/10000*(5267/10000)*(1-i.T/4)) &&
  decide ((pairRadius m*(1+4/(8+m)))^2 ≤ (85/100)^2*(2*m/(8+m)))

set_option maxRecDepth 100000 in
theorem pair_tests : ((List.range 27).all fun j => pairTest (2*(j+3))) = true := by
  decide +kernel

theorem pair_near {m : ℕ} (h6 : 6 ≤ m) (hm : m < 60) (he : Even m) :
    MixedAt 2 m (pairRadius m) := by
  have h2 : 2*(m/2) = m := Nat.mul_div_cancel' he.two_dvd
  have ht := range_mem pair_tests (show m/2-3 < 27 by omega)
  rw [show 2*(m/2-3+3) = m by omega] at ht
  simp only [pairTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := ht
  have hm2 : 2 ≤ m := by omega
  have hc := lower_check (by norm_num) hm2 he (by norm_num) h1
  have hx := input_x (h := 2) (by norm_num) hm2 he
  have hT := input_T (h := 2) (by norm_num) hm2 he
  have e2 := (Rat.cast_le (K := ℝ)).mpr h2
  have e3 := (Rat.cast_le (K := ℝ)).mpr h3
  have e4 := (Rat.cast_le (K := ℝ)).mpr h4
  push_cast at hc e2 e3 e4
  rw [hx,hT] at e2 e3
  have hr : pairRadius m ≤ 7/10 := by unfold pairRadius; split_ifs <;> norm_num
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at hr'
  intro q
  refine Pair.win h6 he hc (by linarith only [hr']) ?_ ?_ ?_
  · norm_num at e2 ⊢; linarith only [e2]
  · norm_num at e3 ⊢; linarith only [e3]
  · norm_num at e4 ⊢; linarith only [e4]

end
end Halfspace.Two.Form
