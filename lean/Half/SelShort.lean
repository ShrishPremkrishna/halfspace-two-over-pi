import Half.SelCharge

/-! # The two center projections of a short edge, stored with one added -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section

def direct (r s : Row) (m X : ℕ) := (3*m*AA+r.l^2-s.r^2-X^2)/(2*m*A)
def capCode (r : Row) (m X : ℕ) := A+cap lines r.l X m
def combined (m X : ℕ) := 3*A-ceilQ (X*X) (m*A)
def facing (r s : Row) (m X : ℕ) := max (direct r s m X) (combined m X-capCode s m X)

lemma cut_sub_two (a b c : ℕ) : ((a-b-c:ℕ):ℝ) = max ((a:ℝ)-b-c) 0 := by
  rw [Nat.sub_sub,cast_cut,Nat.cast_add,sub_add_eq_sub_sub]

lemma direct_bound {m X : ℕ} {t R S : ℝ} {r s : Row} (hm : 2 ≤ (m:ℝ))
    (ht : |t| ≤ (X:ℝ)/A) (hs : t^2 ≤ m)
    (hl : (r.l:ℝ)/A ≤ R) (hu : S ≤ (s.r:ℝ)/A) (hs₀ : 0 ≤ S) (hs₁ : S ≤ 1.06) :
    0 ≤ axis m t R S+1 ∧ (direct r s m X:ℝ)/A ≤ axis m t R S+1 := by
  have ha := apos
  have hm' : 0 < (m:ℝ) := by linarith
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,div_pow,le_div_iff₀ (by positivity)] at h₁
  have h₂ := pow_le_pow_left₀ (by positivity) hl 2
  rw [div_pow,div_le_iff₀ (by positivity)] at h₂
  have h₃ := pow_le_pow_left₀ hs₀ hu 2
  rw [div_pow,le_div_iff₀ (by positivity)] at h₃
  have h₄ : 0 ≤ axis m t R S+1 := by
    unfold axis
    field_simp
    linarith only [hm,hs,sq_nonneg R,pow_le_pow_left₀ hs₀ hs₁ 2]
  refine ⟨h₄,(div_le_div_of_nonneg_right (down_le _ _) ha.le).trans ?_⟩
  rw [cut_sub_two,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    ← max_div_div_right (by positivity),← max_div_div_right ha.le,zero_div,zero_div]
  apply max_le _ h₄
  push_cast
  rw [aa_sq,axis]
  field_simp
  linarith only [h₁,h₂,h₃]

lemma combined_bound {m X : ℕ} {t R S : ℝ} (hm : 0 < (m:ℝ))
    (ht : |t| ≤ (X:ℝ)/A) (hs : t^2 ≤ m) :
    (combined m X:ℝ)/A ≤ (axis m t R S+1)+(axis m (-t) S R+1) := by
  have ha := apos
  have hh : (axis m t R S+1)+(axis m (-t) S R+1) = 3-t^2/m := by
    unfold axis
    field_simp
    ring
  rw [hh,combined,cast_cut,← max_div_div_right ha.le,zero_div,sub_div,Nat.cast_mul,
    Nat.cast_ofNat,mul_div_cancel_right₀ _ ha.ne']
  refine max_le (sub_le_sub le_rfl ?_) (by linarith only [(div_le_one hm).mpr hs])
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_up _ _) ha.le)
  rw [Nat.cast_mul,Nat.cast_mul]
  have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at h
  field_simp at h ⊢
  linarith only [h]

lemma facing_bound {m X : ℕ} {r s : Row} {q q' : ℝ}
    (hd : 0 ≤ q+1 ∧ (direct r s m X:ℝ)/A ≤ q+1)
    (ht : (combined m X:ℝ)/A ≤ (q+1)+(q'+1))
    (hc : q'+1 ≤ (capCode s m X:ℝ)/A) :
    (facing r s m X:ℝ)/A-1 ≤ q := by
  rw [sub_le_iff_le_add,facing,Nat.cast_max,← max_div_div_right apos.le]
  refine max_le hd.2 ?_
  rw [cast_cut,← max_div_div_right apos.le,zero_div,sub_div]
  exact max_le (by linarith only [ht,hc]) hd.1

lemma cap_code {m X : ℕ} {r : Row} {q t x loss : ℝ} (hf : Face r.l m q t x loss)
    (ht : t ≤ (X:ℝ)/A) : q+1 ≤ (capCode r m X:ℝ)/A := by
  rw [capCode,Nat.cast_add,add_div,div_self apos.ne',add_comm]
  exact add_le_add le_rfl (hf.cap_bound ht)

structure Compatible (r s : Row) (m X : ℕ) (q q' : ℝ) : Prop where
  first : direct r s m X ≤ capCode r m X
  second : direct s r m X ≤ capCode s m X
  both : combined m X ≤ capCode r m X + capCode s m X
  front : (facing r s m X:ℝ)/A-1 ≤ q
  back : (facing s r m X:ℝ)/A-1 ≤ q'

lemma compatible_of_bounds {m X : ℕ} {r s : Row} {q q' : ℝ}
    (hd : 0 ≤ q+1 ∧ (direct r s m X:ℝ)/A ≤ q+1)
    (hd' : 0 ≤ q'+1 ∧ (direct s r m X:ℝ)/A ≤ q'+1)
    (ht : (combined m X:ℝ)/A ≤ (q+1)+(q'+1))
    (hc : q+1 ≤ (capCode r m X:ℝ)/A) (hc' : q'+1 ≤ (capCode s m X:ℝ)/A) :
    Compatible r s m X q q' := by
  have h (x y : ℕ) (he : (x:ℝ)/A ≤ (y:ℝ)/A) :=
    Nat.cast_le.mp ((div_le_div_iff_of_pos_right apos).mp he)
  refine ⟨h _ _ (hd.2.trans hc),h _ _ (hd'.2.trans hc'),h _ _ ?_,
    facing_bound hd ht hc',facing_bound hd' (ht.trans_eq (add_comm _ _)) hc⟩
  rw [Nat.cast_add,add_div]
  exact ht.trans (add_le_add hc hc')

end
end Halfspace.Two.Sel.Middle
