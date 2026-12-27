import Half.BoxEdge

/-! Boundary tests, and coverage by the rows which passed them. -/
namespace Halfspace.Two.Sel.Middle.Packed

variable {a : Param} {r : Row} {ceiling : Nat}

theorem first_bound (hr : Ready a r)
    (h : dominates (a.last+1-140) (r.start-140) (ones 32 (a.last+1-140) * ceiling)
      (r.startL+slot r 0 0) = true) :
    scalarPrice a true r.l A 0 2 r.start + V r r.start 0 0 ≤ ceiling := by
  let i := r.start-140
  have hl := hr.lo
  have hh := hr.hi
  have hi : i+140 = r.start := by unfold i; omega
  have hp (j : Nat) (hj : j ≤ i) := hr.left j (by omega)
  have hb (j : Nat) (hj : j ≤ i) :
      lane 32 j r.startL + lane 32 j (slot r 0 0) < 2^31 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (hp j hj).2 (hr.bound _ _ _)) (by decide)
  have he (j : Nat) (hj : j ≤ i) : lane 32 j (r.startL+slot r 0 0) =
      lane 32 j r.startL + lane 32 j (slot r 0 0) :=
    lane_add (fun k hk => Nat.lt_trans (hb k (by omega)) (by decide))
  have hs (j : Nat) (hj : j ≤ i) : lane 32 j (r.startL+slot r 0 0) < 2^31 := by
    rw [he j hj]
    exact hb j hj
  have hfirst : lane 32 i (r.startL+slot r 0 0) ≤ ceiling := by
    by_cases hc : ceiling < 2^31
    · rw [Nat.mul_comm (ones _ _) ceiling] at h
      have hc' (j : Nat) (hj : j ≤ i) :
          lane 32 j (ceiling * ones 32 (a.last+1-140)) = ceiling :=
        (lane_repeat (Nat.lt_trans hc (by decide : 2^31 < 2^32)) (by decide) _ _).trans
          (ite_eq_left (by omega))
      have ht := dominates_le (by omega : i < a.last+1-140) (Nat.le_refl i)
        (fun j hj => lt_of_eq_of_lt (hc' j hj) hc) hs h
      rw [hc' i (by omega)] at ht
      exact ht
    · exact Nat.le_trans (Nat.le_of_lt (hs i (by omega))) (Nat.le_of_not_gt hc)
  rw [he i (by omega), (hp i (by omega)).1, hi] at hfirst
  exact hfirst

theorem scalar_row (hr : Ready a r) (h : boundary a ceiling r = true) :
    ScalarRow a ceiling r := by
  simp only [boundary, Bool.and_eq_true] at h
  have hl := hr.lo
  have mono (t k k' f : Nat) (ht : r.start ≤ t) (ht' : t ≤ a.last) (hk : k ≤ k')
      (hk' : k' ≤ 4) (hf : f ≤ 5) : V r t k' f ≤ V r t k f := by
    induction k', hk using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ j _ ih =>
      have he := at_allN (show allN 4 (fun z =>
        dominates (a.last+1-140) (r.start-140) (slot r z f) (slot r (z+1) f)) = true from
          (Bool.and_eq_true_iff.mp (at_allN h.2 (i := f) (by omega))).2) (i := j) (by omega)
      apply Nat.le_trans _ (ih (by omega))
      exact dominates_le (by omega : t-140 < a.last+1-140) (by omega : r.start-140 ≤ t-140)
        (fun i _ => Nat.lt_of_le_of_lt (hr.bound j f i) (by decide))
        (fun i _ => Nat.lt_of_le_of_lt (hr.bound (j+1) f i) (by decide)) he
  refine ⟨hr.lo, hr.hi, hr.radius, hr.delay_eq, hr.center, first_bound hr h.1.2, ?_, mono⟩
  intro t k f ht ht' hk hf
  have he := (Bool.and_eq_true_iff.mp (at_allN h.2 (i := f) (by omega))).1
  have hd := dominates_le (by omega : t-140 < a.last+1-140) (by omega : r.start-140 ≤ t-140)
    (fun i _ => Nat.lt_of_le_of_lt (hr.bound 4 f i) (by decide))
    (fun i hi => Nat.lt_of_le_of_lt (hr.right i (by omega)).2 (by decide)) he
  rw [(hr.right (t-140) (by omega)).1, Nat.sub_add_cancel (by omega)] at hd
  exact Nat.le_trans hd (mono t k 4 f ht ht' hk (by omega) hf)

def Pairs (cuts : List Nat) := cuts.zip cuts.tail

def Radii (cuts : List Nat) : Prop :=
  ∀ x y, (x,y) ∈ Pairs cuts → x*1000 < y*1000 ∧ y*1000 ≤ L

theorem cut_radii : Radii radCuts := by
  have h : (Pairs radCuts).all (fun p =>
      p.1*1000 < p.2*1000 && p.2*1000 ≤ L) = true := by decide +kernel
  intro x y hxy
  have he := List.all_eq_true.mp h _ hxy
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using he

def Scans (a : Param) (rows : List Row) (cuts : List Nat) : Prop :=
  ∀ x y, (x,y) ∈ Pairs cuts →
    centerOK a (x*1000) (y*1000) ((a.last+1)*grid) = true ∨
      ∃ r ∈ rows, r.l = x*1000 ∧ r.r = y*1000

def Built (a : Param) (ceiling : Nat) (cuts : List Nat) (rows : List Row) : Prop :=
  (∀ r ∈ rows, boundary a ceiling r = true) →
    Scans a rows cuts ∧ ∀ r ∈ rows, Ready a r

theorem rejected (cuts : List Nat) : Built a ceiling cuts [default] := by
  intro h
  have he := h default (by simp)
  simp only [boundary, Bool.and_eq_true, decide_eq_true_eq] at he
  exact False.elim ((by decide : ¬ 140 ≤ (default : Row).start) he.1.1)

theorem built_rows (ha : Domain a) (cuts : List Nat) (hc : Radii cuts) (pots : List Pot) :
    Built a ceiling cuts (buildRows a (basis a true) (basis a false) cuts pots) := by
  induction cuts generalizing pots with
  | nil =>
    simp only [buildRows]
    split
    · intro _
      simp [Scans, Pairs]
    · exact rejected _
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [buildRows]
      split
      · intro _
        simp [Scans, Pairs]
      · exact rejected _
    | cons y ys =>
      have hp : Pairs (x::y::ys) = (x,y)::Pairs (y::ys) := rfl
      have hxy := hc x y (by rw [hp]; exact List.mem_cons_self)
      have ht : Radii (y::ys) := by
        intro u v huv
        exact hc u v (by rw [hp]; exact List.mem_cons_of_mem _ huv)
      simp only [buildRows]
      split
      · rename_i hskip
        intro hb
        obtain ⟨hs, hr⟩ := ih ht pots hb
        refine ⟨?_, hr⟩
        intro u v huv
        rw [hp, List.mem_cons] at huv
        rcases huv with he|he
        · cases he; exact Or.inl hskip
        · exact hs _ _ he
      · cases pots with
        | nil => exact rejected _
        | cons p ps =>
          dsimp only
          split
          · rename_i hgood
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
            let row := makeRow a (basis a true) (basis a false) (x*1000) (y*1000) p
            have hrow : Ready a row :=
              ⟨hgood.1.1.1.1, hgood.1.1.1.2, hxy, rfl, hgood.2, ⟨p.values,rfl⟩, rfl,
                cost_price ha false (x*1000) A 0 2, cost_price ha true (x*1000) A 0 2⟩
            intro hb
            obtain ⟨hs, hr⟩ := ih ht ps (fun s h => hb s (List.mem_cons_of_mem _ h))
            constructor
            · intro u v huv
              rw [hp, List.mem_cons] at huv
              rcases huv with he|he
              · cases he; exact Or.inr ⟨row, List.mem_cons_self, rfl, rfl⟩
              · rcases hs _ _ he with h|⟨s, h, hl, hr'⟩
                · exact Or.inl h
                · exact Or.inr ⟨s, List.mem_cons_of_mem _ h, hl, hr'⟩
            · intro s h
              rcases List.mem_cons.mp h with he|he
              · subst s; exact hrow
              · exact hr s he
          · exact rejected _

end Halfspace.Two.Sel.Middle.Packed
