import Half.SelGapCode

/-! # The nonconsecutive guard, advance, and edge gaps -/

namespace Halfspace.Two.Sel.Middle
open Real
noncomputable section
variable {p : Param} {n : ℕ} {a : Fin n → ℝ} {k l : Fin n → ℤ}
  {H β : ℝ} {m M P : ℕ} {r s : Row}

lemma rounded_beyond {v w : ℕ} {x : ℝ} (hw : 0 < w) (hx : (v:ℝ)/A ≤ x) :
    Path.Beyond ((w:ℝ)/A) (min 5 (ceilQ v w)) x := by
  have ha := apos
  have hp : 0 < (w:ℝ) := by positivity
  right
  have h := (Nat.cast_le (α := ℝ) |>.mpr (min_le_right 5 (ceilQ v w))).trans_lt (up_lt v w hw)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ hp] at h
  rw [← mul_div_assoc]
  exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right ha).mpr h) hx

lemma rounded_span {v w : ℕ} {x : ℝ} (hw : 0 < w) (hx : x ≤ (v:ℝ)/A) :
    min 5 (ceilQ v w) = 5 ∨ x ≤ ((min 5 (ceilQ v w):ℕ):ℝ)*((w:ℝ)/A) := by
  rcases le_total 5 (ceilQ v w) with h|h
  · exact Or.inl (min_eq_left h)
  right
  rw [min_eq_right h,← mul_div_assoc]
  exact hx.trans (div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mp (le_up v w)) apos.le)

lemma round_shift {v : ℕ} {x : ℝ} (hx : (v:ℝ)/A ≤ x) : spacing*((v/grid:ℕ):ℝ) ≤ x := by
  have hg : 0 < (grid:ℝ) := by norm_num [grid]
  refine (mul_le_mul_of_nonneg_left (down_le v grid) spacing_pos.le).trans ?_
  unfold spacing
  exact le_trans (le_of_eq (by field_simp)) hx

structure Pair (p : Param) (a : Fin n → ℝ) (H β : ℝ) (k l : Fin n → ℤ)
    (r s : Row) (M : ℕ) : Prop where
  norm : Path.Normalized a H β
  bounds : Bounds p H β
  src : Active a H β k
  dst : Active a H β l
  row : Occupies p a β k r
  next : Occupies p a β l s
  mass_eq : mass (l-k) = M
  mass_pos : 0 < M
  even : M % 2 = 0
  inc : score a k < score a l

lemma pair_exists (ha : Path.Normalized a H β) (hd : Bounds p H β)
    (hk : Active a H β k) (hl : Active a H β l) (hr : Occupies p a β k r)
    (hs : Occupies p a β l s) (h : score a k < score a l) :
    ∃ M, Pair p a H β k l r s M := by
  obtain ⟨m,hm,he⟩ := change_even hk.hit.parity hl.hit.parity
    (by intro hh; rw [hh] at h; exact lt_irrefl _ h)
  exact ⟨2*m,ha,hd,hk,hl,hr,hs,by push_cast; exact he,by omega,by omega,h⟩

namespace Pair
variable (e : Pair p a H β k l r s M)
include e

lemma rad : radius a (l-k) ≤ ((r.r+s.r:ℕ):ℝ)/A := by
  refine (radius_sub e.norm.unit l k).trans ((add_le_add e.next.upper e.row.upper).trans_eq ?_)
  rw [Nat.cast_add,add_comm,add_div]

lemma pos : 0 < score a (l-k) := by rw [score_sub]; exact sub_pos.mpr e.inc

lemma projection_hi : score a l - score a k ≤ (projection p M:ℝ)/A := by
  rw [← score_sub]
  exact (le_abs_self _).trans (projection_bound e.norm e.bounds e.mass_eq)

lemma projection_lo :
    (Nat.sqrt (M*AA-(r.r+s.r)*(r.r+s.r)):ℝ)/A ≤ score a l-score a k := by
  rw [← score_sub]
  exact unscaled_gap e.norm e.mass_eq.ge e.pos.le e.rad

lemma guarded (hs : s.r ≤ 750000) (hm : 4 ≤ mass (l-k)) :
    Path.Beyond ((projection p 2:ℝ)/A) (delay p r.r) (score a l-score a k) := by
  have hr : radius a (l-k) ≤ ((r.r+750000:ℕ):ℝ)/A :=
    e.rad.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) apos.le)
  have hh : 4 ≤ M := by rw [e.mass_eq] at hm; exact_mod_cast hm
  have h₀ := e.even
  have h := (least_bounds p _ 48 4 M (by omega) hh
    (least_feasible e.norm e.bounds e.mass_eq hr)).2
  rw [← score_sub]
  exact rounded_beyond (proj_two_pos e.bounds)
    (unscaled_gap e.norm ((Nat.cast_le.mpr h).trans_eq e.mass_eq.symm) e.pos.le hr)

lemma far_shift (hm : m ≤ M) (h₀ : 0 < m) (he : m%2 = 0) :
    let P := r.r+s.r
    let m' := leastMass p P ((100-m)/2) m
    spacing*((gapAt p P m'/grid:ℕ):ℝ) ≤ β*(score a l-score a k) := by
  obtain ⟨hl,hu⟩ := least_bounds p _ ((100-m)/2) m M (he.trans e.even.symm) hm
    (least_feasible e.norm e.bounds e.mass_eq e.rad)
  rw [← score_sub]
  exact round_shift (gap_code e.norm e.bounds ((Nat.cast_le.mpr hu).trans_eq e.mass_eq.symm)
    (h₀.trans_le hl) e.pos.le e.rad)

lemma near_shift {y : ℕ} (hy : (y:ℝ)/A ≤ score a l-score a k) :
    spacing*((max (p.b*y/A) (y^3/(M*(Nat.sqrt (M*AA)+1)*A))/grid:ℕ):ℝ) ≤
      β*(score a l-score a k) := by
  rw [← score_sub] at hy ⊢
  exact round_shift (short_gap e.norm e.bounds e.mass_eq e.mass_pos hy)

end Pair
end
end Halfspace.Two.Sel.Middle
