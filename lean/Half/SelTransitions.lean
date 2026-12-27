import Half.SelShort

/-! # Every pair falls under a successful short or far transition -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k j : Fin n → ℤ}
  {H β : ℝ} {r s : Row} {M m y X C : ℕ}

def shortShift (p : Param) (m y : ℕ) :=
  max (p.b*y/A) (y^3/(m*(Nat.sqrt (m*AA)+1)*A)) / grid
def advances (p : Param) (X : ℕ) := min 5 (ceilQ X (projection p 2))
def fee (r s : Row) (m y X : ℕ) := charge lines r.l (facing r s m X) y X m
def needed (r s : Row) (m y X : ℕ) := label (fee s r m y X)
def allowed (r s : Row) (m y X : ℕ) := label ((A:ℤ)-fee r s m y X)
def sidePrice (p : Param) (left : Bool) (r s : Row) (m y X : ℕ) :=
  scalarPrice p left r.l (facing r s m X) y m
def unrestricted (p : Param) (left : Bool) (r : Row) := scalarPrice p left r.l A 0 2

def ShortEdge (p : Param) (r s : Row) (m y X : ℕ) :=
  ScalarEdge p r s (shortShift p m y) (advances p X) (needed r s m y X) (allowed r s m y X)
    (sidePrice p false r s m y X) (sidePrice p true s r m y X)

lemma short_ok {q q' : ℝ} (h : Compatible r s m X q q') (hc : ScalarShort p r s m y X) :
    ShortEdge p r s m y X := by
  unfold ScalarShort at hc
  dsimp only at hc
  split at hc
  next hh =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
    rcases hh with (h₁|h₁)|h₁
    · exact (h.first.not_gt h₁).elim
    · exact (h.second.not_gt h₁).elim
    · exact (h.both.not_gt h₁).elim
  exact hc

namespace Pair
variable (e : Pair p a H β k j r s M)
include e

lemma compatible (hr : ScalarRow p C r) (hs : ScalarRow p C s)
    (ht : score a j-score a k ≤ (X:ℝ)/A) :
    Compatible r s M X (frontQ a k j M) (frontQ a j k M) := by
  have h₀ := e.mass_pos
  have he := e.even
  have hm : (2:ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have h₁ := score_sq e.norm.unit (j-k)
  rw [score_sub,e.mass_eq] at h₁
  have h₂ : |score a j-score a k| ≤ (X:ℝ)/A := by rwa [abs_of_pos (sub_pos.mpr e.inc)]
  have h₃ := direct_bound hm h₂ h₁ e.row.lower e.next.upper (radius_nonneg _ _) e.dst.rad.le
  have h₄ := direct_bound hm (by rw [abs_sub_comm]; exact h₂ :
    |score a k-score a j| ≤ (X:ℝ)/A) (by rw [sub_sq_comm]; exact h₁)
    e.next.lower e.row.upper (radius_nonneg _ _) e.src.rad.le
  have ht' := combined_bound (R := radius a k) (S := radius a j) (by positivity) h₂ h₁
  rw [neg_sub] at ht'
  obtain ⟨z,hz⟩ := e.src.hit
  obtain ⟨w,hw⟩ := e.dst.hit
  exact compatible_of_bounds h₃ h₄ ht'
    (cap_code (e.front (hr.radius.1.trans_le hr.radius.2) hz) ht)
    (cap_code (e.back (hs.radius.1.trans_le hs.radius.2) hw) ht)

omit e in
lemma steps {low d fuel x : ℕ} (h : ScalarSteps p r s M low d fuel x)
    (hl : (low:ℝ)/A ≤ score a j-score a k) (hu : score a j-score a k ≤ (x:ℝ)/A) :
    ∃ y X : ℕ, (y:ℝ)/A ≤ score a j-score a k ∧ score a j-score a k ≤ (X:ℝ)/A ∧
      ScalarShort p r s M y X := by
  have hA := apos
  induction fuel generalizing x with
  | zero => rw [ScalarSteps] at h; contradiction
  | succ fuel ih =>
    have hx := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hA).mp (hl.trans hu))
    rw [ScalarSteps,ite_eq_right (not_lt.mpr hx)] at h
    let y := max low (x-stepSize p M d x)
    rcases le_total ((y:ℝ)/A) (score a j-score a k) with h'|h'
    · exact ⟨y,x,h',hu,h.1⟩
    rcases h.2 with h₁|h₁
    · exact ⟨y,x,by rw [show y = low from h₁]; exact hl,hu,h.1⟩
    exact ih h₁ h'

lemma transition (hr : ScalarRow p C r) (hs : ScalarRow p C s)
    {fuel : ℕ} (h : ScalarMasses p r s fuel m) (hm : m ≤ M) (hm' : 0 < m)
    (he : m%2 = 0) (hsix : m ≤ 8) :
    (∃ shift : ℕ, spacing*shift ≤ β*(score a j-score a k) ∧
      ScalarEdge p r s shift 5 0 4 (unrestricted p false r) (unrestricted p true s)) ∨
    (M = 2 ∨ M = 4 ∨ M = 6) ∧
      ∃ y X : ℕ, (y:ℝ)/A ≤ score a j-score a k ∧ score a j-score a k ≤ (X:ℝ)/A ∧
        Compatible r s M X (frontQ a k j M) (frontQ a j k M) ∧ ShortEdge p r s M y X := by
  have h₀ := e.even
  induction fuel generalizing m with
  | zero => rw [ScalarMasses] at h; contradiction
  | succ fuel ih =>
    rw [ScalarMasses] at h
    dsimp only at h
    split at h
    · exact Or.inl ⟨_,e.far_shift hm hm' he,h⟩
    next htest =>
      rcases hm.eq_or_lt with h'|h'
      · subst m
        obtain ⟨y,X,hy,hX,hstep⟩ := steps h.1 e.projection_lo e.projection_hi
        have hc := e.compatible hr hs hX
        right
        refine ⟨?_,y,X,hy,hX,hc,short_ok hc hstep⟩
        simp only [Bool.or_eq_true,beq_iff_eq] at htest
        omega
      simp only [Bool.or_eq_true,beq_iff_eq] at htest
      exact ih h.2 (by omega) (by omega) (by omega) (by omega)

end Pair
end
end Halfspace.Two.Sel.Middle
