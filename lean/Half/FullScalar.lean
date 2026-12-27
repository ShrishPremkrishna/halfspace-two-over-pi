import Half.FullInner

/-! # The scalar test as one computation on a list of multiplicities -/
namespace Halfspace.Two.Test.Full
open Finset Real

/-- The price condition in natural numbers; every weight is at most m. -/
def priceNat (g : Groups) (d J H m : ℕ) : Bool :=
  (g.all fun p => Nat.ble p.1 m) &&
    Nat.ble ((2000000*(J*m+fold (fun a => 3*a-m) g))^2) ((3*J*H)^2*d)

lemma price_nat {g : Groups} {d J H m : ℕ} (hd : (d:ℤ) = energy g) (hJ : 0 < J)
    (h : priceNat g d J H m = true) : priceGuard (aggregate g) J H m = true := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have ho : overSum (aggregate g) m = 0 := by
    change (groupSum g fun a => max 0 ((a:ℤ)-m) : ℤ) = 0
    rw [groupSum_congr (h := fun _ => 0) fun p hp => ?_]
    · simp [groupSum]
    · have := Nat.le_of_ble_eq_true (List.all_eq_true.mp h₁ p hp)
      exact max_eq_left (by omega)
  have hs : chargeSum (aggregate g) m = (fold (fun a => 3*a-m) g : ℕ) := by
    rw [fold_cast]
    change (groupSum g fun a => max 0 (3*(a:ℤ)-m) : ℤ) = groupSum g fun a => ((3*a-m : ℕ) : ℤ)
    exact groupSum_congr fun p _ => by omega
  apply decide_eq_true
  refine ⟨by exact_mod_cast hJ,Int.natCast_nonneg _,Int.natCast_nonneg _,ho,?_⟩
  rw [hs,show secondSum (aggregate g) = d from hd.symm]
  exact_mod_cast Nat.le_of_ble_eq_true h₂

structure Shared where
  spec : ShiftSpec
  Z : ℕ
  H : ℕ
  V : ℕ
  J : ℕ
  stop : ℕ
  X : ℕ
  steps : List (ℕ × ℕ)

structure SharedValid (c : Shared) : Prop where
  entry : InnerEntry c.spec c.stop
  H : c.spec.H = c.H
  V : c.spec.V = c.V
  J : c.spec.J = c.J
  z : c.spec.z = 10000*(c.Z:ℤ)
  pos : 0 < c.Z
  X : c.X = c.stop*c.stop
  steps : ∃ ss, looks c.Z ss c.steps = true

/-- The weight in place j from the top. Used only as a witness. -/
def heavy (j : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, m::ms => if j ≤ (m::ms).sum then max a (heavy j (a+1) ms) else 0

def tryShared (cells : Cells) (σ : ℕ) (ms : List ℕ) (g : Groups) (L : Law) (c : Shared) : Bool :=
  let b := heavy 1 1 ms
  priceNat g L.d 2 c.H (max b (3*heavy 2 1 ms)) &&
  (priceNat g L.d 4 c.V (max b (3*heavy 4 1 ms)) &&
    lawTest L c.Z (c.J+((L.d+σ*σ)*arcsFrom c.steps ms L.d c.X 0 cells*7981/(20000000000*σ)+1)))

def scalarTest (cells : Cells) (σ : ℕ) (cs : List Shared) (ms : List ℕ) : Bool :=
  let g := groupsOf 1 ms
  lawGuard g && cs.any (tryShared cells σ ms g (lawOf g))

noncomputable section
variable {n : ℕ}

lemma arc_units {σ d A : ℕ} (hσ : 0 < σ) :
    √d*(A:ℝ)/1000000000000/area ≤
      (((d+σ*σ)*A*7981/(20000000000*σ)+1 : ℕ) : ℝ)/1000000 := by
  have hσ' : 0 < (σ:ℝ) := by exact_mod_cast hσ
  have h₁ : √(d:ℝ) ≤ ((d:ℝ)+σ*σ)/(2*σ) := by
    rw [le_div_iff₀ (by positivity)]
    have := sq_sqrt (Nat.cast_nonneg d : (0:ℝ) ≤ d)
    linarith only [this,sq_nonneg (√(d:ℝ)-σ)]
  have h₂ : 1/area ≤ 0.7981 := by
    rw [div_le_iff₀ area_pos]
    linarith only [area_lower]
  have h₃ : (((d:ℝ)+σ*σ)*A*7981/(20000000000*σ)) ≤
      (((d+σ*σ)*A*7981/(20000000000*σ)+1 : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (show 0 < 20000000000*σ by positivity)
      (a := (d+σ*σ)*A*7981)
    rw [div_le_iff₀ (by positivity)]
    have h' : (d+σ*σ)*A*7981 ≤ ((d+σ*σ)*A*7981/(20000000000*σ)+1)*(20000000000*σ) := by
      linarith only [h]
    exact_mod_cast h'
  calc
    _ = √(d:ℝ)*(1/area)*((A:ℝ)/1000000000000) := by ring
    _ ≤ ((d:ℝ)+σ*σ)/(2*σ)*0.7981*((A:ℝ)/1000000000000) := by
      have := area_pos
      gcongr
    _ = (((d:ℝ)+σ*σ)*A*7981/(20000000000*σ))/1000000 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right h₃ (by norm_num)

theorem scalar_stable {k : Fin n → ℤ} {ms : List ℕ} {cells : Cells} {σ : ℕ} {cs : List Shared}
    (hw : Matches (fun i => (k i).natAbs) (groupsOf 1 ms)) (hσ : 0 < σ)
    (hcell : cellsOk 0 cells = true) (hcs : ∀ c ∈ cs, SharedValid c)
    (h : scalarTest cells σ cs ms = true) : Stable k 0.70 := by
  apply reflect_stable
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have hL := law_valid h₁
  obtain ⟨c,hc,hc'⟩ := List.any_eq_true.mp h₂
  have hv := hcs c hc
  let L := lawOf (groupsOf 1 ms)
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hc'
  obtain ⟨hr,ht⟩ := Bool.and_eq_true_iff.mp hq
  have hm : mass (block fun i => (k i).natAbs) = (L.d:ℝ) := by
    rw [hw.energy_eq]
    exact_mod_cast (congrArg (Int.cast (R := ℝ)) hL.d).symm
  have hpos : 0 < mass (block fun i => (k i).natAbs) := by
    rw [hm]; exact_mod_cast hL.pos
  have hrep := original_rep hw
  have h2 := price_valid hrep hpos (price_nat hL.d (by norm_num) hp)
  have h4 := price_valid hrep hpos (price_nat hL.d (by norm_num) hr)
  refine lawTest_stable hw hL hv.pos ht fun v ho hu => ?_
  obtain ⟨ss,hs⟩ := hv.steps
  have hd : ShiftData (unitBlock (block fun i => (k i).natAbs)) v (micro c.spec.H)
      (micro c.spec.V) c.spec.cap := by
    refine ⟨unit_self hpos,hu,by rw [unitBlock,hat_dot,ho,mul_zero],fun m hm => ?_,?_,?_⟩
    · rw [hv.H]
      have := h2.project m (by rw [hm]; norm_num)
      simpa [hm] using this
    · rw [hv.V]; simpa using h4
    · intro hh; rw [hv.entry.uncapped] at hh; exact absurd hh (by decide)
  refine (arc_shift hw (even_block (hw.total.trans hL.even)) hm hL.pos hv.entry hv.z hv.X hs
    hcell hd).trans ?_
  rw [hv.J]
  refine (add_le_add le_rfl (arc_units (σ := σ) hσ)).trans_eq ?_
  unfold micro
  push_cast
  ring

end
end Halfspace.Two.Test.Full
