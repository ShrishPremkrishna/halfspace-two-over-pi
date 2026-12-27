import Half.MatrixConcave

/-! # Positive coefficients imply the ten comparisons -/
namespace Halfspace.Two.Form
open Sample Real Lean.Grind.CommRing Halfspace.Two.Poly

section Generic
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] (l : ℕ → R) (M h y d : R)
def fN := (l 10*M-l 15)*d-(l 4*h+l 6)*y
def fD := (l 4*M+l 4*h-l 10)*d-l 4*y
def xN := l 4*((M+l 2*h)*d-y)
def xD := (l 4*(M+l 2*h)-l 2)*((M+l 2*h)*d-y)-(l 6*M-l 3)*d
def eN := xN l M h (fN l M h (fN l M (h-l 1) y d) (fD l M (h-l 1) y d))
  (fD l M h (fN l M (h-l 1) y d) (fD l M (h-l 1) y d))
def eD := xD l M h (fN l M h (fN l M (h-l 1) y d) (fD l M (h-l 1) y d))
  (fD l M h (fN l M (h-l 1) y d) (fD l M (h-l 1) y d))
def drift := l 49*(h+l 3)
end Generic

def expr (M h p q dn : Expr) (three : Bool) (i : ℕ) : Expr :=
  @nums Expr ⟨Expr.add⟩ ⟨Expr.sub⟩ ⟨Expr.mul⟩ ⟨Expr.pow⟩ Expr.natCast M h p q three dn i
def endN := @eN Expr ⟨Expr.add⟩ ⟨Expr.sub⟩ ⟨Expr.mul⟩ Expr.natCast
def endD := @eD Expr ⟨Expr.add⟩ ⟨Expr.sub⟩ ⟨Expr.mul⟩ Expr.natCast
def ratN := @xN Expr ⟨Expr.add⟩ ⟨Expr.sub⟩ ⟨Expr.mul⟩ Expr.natCast
def ratD := @xD Expr ⟨Expr.add⟩ ⟨Expr.sub⟩ ⟨Expr.mul⟩ Expr.natCast
def driftE := @drift Expr ⟨Expr.add⟩ ⟨Expr.mul⟩ Expr.natCast

noncomputable def signs (M h p q dn : Expr) (three : Bool) : Bool :=
  (List.range 12).all fun i => check (expr M h p q dn three i)

def var (k i : ℕ) : Expr := .add (.natCast k) (.var i)
noncomputable def corner (M h y d : ℕ) : Bool :=
  let M := var M 0
  let h := var h 1
  let y := Expr.natCast y
  let d := Expr.natCast d
  signs M h (endN M h y d) (endD M h y d) (driftE h) false

noncomputable section
variable {M h p q : ℝ} {f : ℕ → ℝ}

lemma expr_eval (M h p q dn : Expr) (three : Bool) (i : ℕ) (hi : i < 12) :
    (expr M h p q dn three i).denoteF f =
      nums c (M.denoteF f) (h.denoteF f) (p.denoteF f) (q.denoteF f) three (dn.denoteF f) i := by
  cases three <;> interval_cases i <;> rfl

lemma signs_eval {M h p q dn : Expr} {three : Bool} (hs : signs M h p q dn three = true)
    (hf : ∀ i, 0 ≤ f i) (i : ℕ) (hi : i < 12) :
    0 ≤ nums c (M.denoteF f) (h.denoteF f) (p.denoteF f) (q.denoteF f) three (dn.denoteF f) i := by
  rw [← expr_eval _ _ _ _ _ _ _ hi]
  exact sound _ (List.all_eq_true.mp hs i (List.mem_range.mpr hi)) f hf

/-- The common tangent length and target. -/
abbrev at_ (M h κ x : ℝ) : Prop :=
  Fine h (2*M) κ (Count.target h (4*h+2*M)) (1+6/(4*h+2*M)) x

lemma pair_moments (hq : q ≠ 0) (κ Z a : ℝ) : along h (2*M) κ Z a (p/q) =
    entries h (2*M) (p/q) (h*M*p/q) (h*M*vS c M h p q/(3*q)) a (κ*(p/q)) Z := by
  rw [along,first_eq,second_eq hq]

lemma fine_of_signs {dn : ℝ} (hM : 3 ≤ M) (hh : 3 < h) (hq : 0 < q)
    (hn : ∀ i < 12, 0 ≤ nums c M h p q false dn i) : at_ M h (dn/240) (p/q) := by
  have h2 : 2 ≤ h := by linarith
  have hd : 4*h+2*M = 2*(M+2*h) := by ring
  have hd' : 4*h+6 ≤ 2*(M+2*h) := by linarith
  have hl := loss_nn hd' h2
  have hdp : 0 < 2*(M+2*h) := by linarith
  have gl : 0 < vgl c M h p q := by
    have ht := hn 10 (by norm_num)
    change 0 ≤ vgl c M h p q-c 1 at ht
    simp only [c,Nat.cast_one] at ht ⊢
    linarith
  have gh : 0 < vgh c M h p q := by
    have ht := hn 11 (by norm_num)
    change 0 ≤ vgh c M h p q-c 1 at ht
    simp only [c,Nat.cast_one] at ht ⊢
    linarith
  have n1 : 0 < 2*M-1 := by linarith
  have n3 : 0 < 2*M-3 := by linarith
  have m1 : 0 < M-1 := by linarith
  have s1 : 0 < h-1 := by linarith
  have s2 : 0 < h-2 := by linarith
  have s3 : 0 < h-3 := by linarith
  have M0 : 0 < M := by linarith
  have h0 : 0 < h := by linarith
  have hc (k : ℕ) : c k = k := rfl
  refine ⟨?_,?_,?_⟩
  · rw [hd,target_eq hd' h2,pair_moments hq.ne',← hd]
    simp only [entries,qa_eq hM h2 hq,qb_eq hM h2 hq,qw_eq hM h2 hq]
    rw [hd]
    have cl {pn pd un um j P u : ℝ} := @cell_nonneg h p q (2*(M+2*h)) (vloss c h (2*(M+2*h)))
      (vtop c (2*(M+2*h))) dn pn pd un um j P u hdp hl hq
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine cl (pn := 2*va c M h p q) n1 (by positivity) ?_ (aa_eq hM h2 hq) ?_
      · exact (mul_div_assoc _ _ _).symm
      · exact_mod_cast hn 0 (by norm_num)
    · refine cl (pn := 2*vb M h p q) s1 (by positivity) ?_ (bb_eq hM h2 hq hh) ?_
      · exact (mul_div_assoc _ _ _).symm
      · exact_mod_cast hn 1 (by norm_num)
    · refine cl (pn := 2*vw c M h p) one_pos (by positivity) ?_ (ww_eq hM h2 hq) ?_
      · rw [one_mul]; exact (mul_div_assoc _ _ _).symm
      · exact_mod_cast hn 2 (by norm_num)
    · refine cl one_pos one_pos (pn := 2*q) (un := q) ?_ ?_ ?_
      · field_simp
      · change (1:ℝ) = _; field_simp
      · exact_mod_cast hn 3 (by norm_num)
    · refine cl (pn := va c M h p q*(h-1)+vb M h p q*(2*M-1)) (mul_pos n1 s1) three_pos ?_
        (ab_eq hM h2 hq) ?_
      · field_simp
      · exact_mod_cast hn 4 (by norm_num)
    · refine cl (pn := va c M h p q+vw c M h p*(2*M-1)) n1 (by positivity) ?_
        (aw_eq hM h2 hq gl) ?_
      · field_simp
      · exact_mod_cast hn 5 (by norm_num)
    · refine cl (pn := va c M h p q+(2*M-1)*q) (un := va c M h p q) n1 one_pos ?_ ?_ ?_
      · field_simp
      · rw [mul_one]; exact qa_eq hM h2 hq
      · exact_mod_cast hn 6 (by norm_num)
    · refine cl (pn := vb M h p q+vw c M h p*(h-1)) s1 (by positivity) ?_
        (bw_eq hM h2 hq hh gh) ?_
      · field_simp
      · exact_mod_cast hn 7 (by norm_num)
    · refine cl (pn := vb M h p q+(h-1)*q) (un := vb M h p q) s1 one_pos ?_ ?_ ?_
      · field_simp
      · rw [mul_one]; exact qb_eq hM h2 hq
      · exact_mod_cast hn 8 (by norm_num)
    · refine cl (pn := vw c M h p+q) (un := vw c M h p) one_pos one_pos ?_ ?_ ?_
      · field_simp
      · rw [mul_one,one_mul]; exact qw_eq hM h2 hq
      · exact_mod_cast hn 9 (by norm_num)
  · rw [first_eq,second_eq hq.ne',heavy_g_eq hM h2 hq hh]
    positivity
  · rw [first_eq,second_eq hq.ne',light_g_eq hM h2 hq]
    positivity

end
end Halfspace.Two.Form
