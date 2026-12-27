import Half.TestSparseSum
import Half.TestHighPrices

/-! # Reusing the high-ratio partitions up to the endpoint cutoff -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {M L : ℝ} {r A : ℤ}

def Physical (k : Fin n → ℤ) (L : ℝ) : Prop :=
  ∀ {C : ℝ} {f : ℝ → ℝ}, 0 ≤ C → IntervalIntegrable f MeasureTheory.volume 0 (π/2) →
    Outside k 1.1 C f → √(mass k)*(∫ t in (0.4:ℝ)..back k 4.5, f t) ≤ C*L*area

lemma from_tiles (hd : 308 ≤ mass k) (hr : ∑ i, vec k i ^ 4 ≤ ((r:ℝ)/10)*mass k)
    (hu : (r:ℝ) ≤ 80) (ht : Tiles r 1100000 400000 1310000 A)
    (hm : 17.55*atto A ≤ M) (hl : 0 ≤ L) (hs : M+0.01227 ≤ 1.25*L) :
    Physical k L := by
  intro C f hc hf hb
  have hp : 0 ≤ mass k := by linarith
  have hi : ArcInput k r 1100000 C f := ⟨hd,hr,hc,by norm_num [micro],by norm_num [micro],
    hf,by rwa [show micro 1100000 = 1.1 by norm_num [micro]]⟩
  have he : bell (4.5*0.84-1.1) ≤ 0.0276 := by
    rw [show (4.5:ℝ)*0.84-1.1 = micro 2680000 by norm_num [micro]]
    refine (bell_grid _).trans (le_trans (b := pico 27600000000) ?_ (by norm_num [pico]))
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (by decide +kernel : upperExp (2680000^2) ≤ 27600000000)) (by norm_num)
  have ht' := back_tail (L := 0.01227) hd (hr.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hu]) hp))
    hf hb hc (by norm_num) he (by norm_num)
  have hu' : back k 4.5 ≤ π/2 := (back_anti _ (by norm_num : (0:ℝ) ≤ 4.5)).trans_eq (back_base _)
  rw [← integral_add_adjacent_intervals
    (sub_arc hf (by norm_num) (by norm_num) ((back_floor hd).trans hu'))
    (sub_arc hf (by norm_num) (back_floor hd) hu'),mul_add]
  linarith only [ht.total hi hm,ht',mul_le_mul_of_nonneg_left hs hc,
    mul_le_mul_of_nonneg_left high_area (mul_nonneg hc hl)]

theorem physical55 (hd : 308 ≤ mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 5.5*mass k) : Physical k 0.0118 := by
  apply from_tiles (M := 0.002381) hd _ _
    (Tiles.add (Tiles.add tiles55_0 tiles55_1 (by norm_num [micro]) (by norm_num [micro])) tiles55_2 (by norm_num [micro]) (by norm_num [micro]))
  all_goals norm_num [atto] at hr ⊢
  exact hr

theorem physical68 (hd : 308 ≤ mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 6.8*mass k) : Physical k 0.0173 := by
  apply from_tiles (M := 0.0092) hd _ _
    (Tiles.add (Tiles.add tiles68_0 tiles68_1 (by norm_num [micro]) (by norm_num [micro])) tiles68_2 (by norm_num [micro]) (by norm_num [micro]))
  all_goals norm_num [atto] at hr ⊢
  exact hr

theorem physical75 (hd : 308 ≤ mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 7.5*mass k) : Physical k 0.0343 := by
  apply from_tiles (M := 0.030543) hd _ _
    (Tiles.add (Tiles.add tiles75_0 tiles75_1 (by norm_num [micro]) (by norm_num [micro])) tiles75_2 (by norm_num [micro]) (by norm_num [micro]))
  all_goals norm_num [atto] at hr ⊢
  exact hr

theorem physical79 (hd : 308 ≤ mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 7.9*mass k) : Physical k 0.0796 := by
  apply from_tiles (M := 0.087149) hd _ _
    (Tiles.add (Tiles.add tiles79_0 tiles79_1 (by norm_num [micro]) (by norm_num [micro])) (Tiles.add tiles79_2 tiles79_3 (by norm_num [micro]) (by norm_num [micro])) (by norm_num [micro]) (by norm_num [micro]))
  all_goals norm_num [atto] at hr ⊢
  exact hr

theorem physical80 (hd : 308 ≤ mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) : Physical k 0.1031 := by
  apply from_tiles (M := 0.116507) hd _ _
    (Tiles.add (Tiles.add (Tiles.add tiles80_0 tiles80_1 (by norm_num [micro]) (by norm_num [micro])) (Tiles.add tiles80_2 tiles80_3 (by norm_num [micro]) (by norm_num [micro])) (by norm_num [micro]) (by norm_num [micro])) (Tiles.add (Tiles.add tiles80_4 tiles80_5 (by norm_num [micro]) (by norm_num [micro])) (Tiles.add tiles80_6 tiles80_7 (by norm_num [micro]) (by norm_num [micro])) (by norm_num [micro]) (by norm_num [micro])) (by norm_num [micro]) (by norm_num [micro]))
  all_goals norm_num [atto] at hr ⊢
  exact hr

end
end Halfspace.Two.Test
