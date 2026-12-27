import Half.FullZones
import Half.TestTwo
import Half.TestSparseSix
import Half.TestSparseEight
import Half.TestSparseFour
import Half.TestHigh
import Half.TestRatioRows

/-! # Completeness: every block with d ≥ 162, maximum at least 3, ratio at most 8

Either a uniform theorem applies or the multiplicity list lies in a zone. -/
namespace Halfspace.Two.Test.Full
open Finset Real
variable {n : ℕ} {k : Fin n → ℤ}

lemma abs_vec (k : Fin n → ℤ) (i : Fin n) : |vec k i| = ((k i).natAbs:ℝ) := by
  unfold vec; rw [Nat.cast_natAbs,Int.cast_abs]

/-- The excess dominates the share of each weight. -/
lemma weight_excess (k : Fin n → ℤ) (i : Fin n) :
    ((k i).natAbs:ℝ)^2*(((k i).natAbs:ℝ)^2-1) ≤ (∑ j, vec k j ^ 4) - mass k := by
  have h := single_le_sum (f := fun j => vec k j ^ 4 - vec k j ^ 2)
    (fun j _ => sub_nonneg.mpr (int_sq_gap (k j))) (mem_univ i)
  rw [sum_sub_distrib,← dot_self_eq] at h
  have ha : ((k i).natAbs:ℝ)^2 = vec k i ^ 2 := by rw [← abs_vec,sq_abs]
  rw [ha]
  refine le_trans (le_of_eq ?_) h
  ring

lemma profile_length (k : Fin n → ℤ) : (profile k).length = 8 := by simp [profile]

def massNat (k : Fin n → ℤ) : ℕ := ∑ i, (k i).natAbs^2

lemma mass_nat (k : Fin n → ℤ) : mass k = massNat k := by
  rw [mass,dot_self_eq,massNat]
  push_cast
  exact sum_congr rfl fun i _ => by rw [← abs_vec,sq_abs]

lemma mass_parity (k : Fin n → ℤ) : ((massNat k : ℕ):ℤ)%2 = (∑ i, k i)%2 := by
  unfold massNat
  push_cast
  change _ ≡ _ [ZMOD 2]
  apply Int.ModEq.sum
  intro i _
  change _%2 = _%2
  rw [sq_abs,sq,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one (k i) with h|h <;> simp [h]

lemma odds_parity (k : Fin n → ℤ) : ((odds k : ℕ):ℤ)%2 = (∑ i, k i)%2 := by
  rw [odds,card_filter]
  push_cast
  change _ ≡ _ [ZMOD 2]
  apply Int.ModEq.sum
  intro i _
  change _%2 = _%2
  rcases Int.emod_two_eq_zero_or_one (k i) with h|h <;> simp [h]

lemma odds_mass (k : Fin n → ℤ) : odds k ≤ massNat k := by
  rw [odds,card_filter,massNat]
  apply sum_le_sum
  intro i _
  split
  · exact Nat.pos_of_ne_zero (pow_ne_zero 2 (by omega))
  · exact Nat.zero_le _

/-- A zone with all weights up to 8. -/
lemma full_zone {z : Zone} {σ : ℕ} (hσ : 0 < σ) (hz : 0 < z.num) (ht : z.top = 1)
    (hc : Covered z (zoneTest σ) noSkip 7) (h8 : ∀ i, (k i).natAbs ≤ 8)
    (hb : ∃ i, 3 ≤ (k i).natAbs) (hi : z.In (profile k)) : Stable k 0.70 := by
  have hf : Fitting k (profile k) := profile_matches h8
  refine hc (plain_sound hz hσ) (profile_length k) le_rfl hi ?_ ?_ k hf
  · rw [ht]
    obtain ⟨i,h⟩ := hb
    exact hf.exists_over.mpr ⟨i,h⟩
  · rw [List.drop_eq_nil_of_le (by rw [profile_length])]; rfl

theorem upper_blocks (R : Replays) (he : (∑ i, k i)%2 = 0) (hd : 162 ≤ mass k)
    (hr : ∑ i, vec k i ^ 4 ≤ 8*mass k) (hb : ∃ i, 3 ≤ (k i).natAbs) (hq : odds k ≠ 0) :
    Stable k 0.70 := by
  have hev : EvenForm k := even_of_total k he
  obtain ⟨D,hD,hpar,hqD⟩ : ∃ D : ℕ, mass k = D ∧ D%2 = 0 ∧ odds k ≤ D :=
    ⟨massNat k,mass_nat k,by have := mass_parity k; omega,odds_mass k⟩
  have hD₀ : 162 ≤ D := by rw [hD] at hd; exact_mod_cast hd
  have hqe : odds k%2 = 0 := by have := odds_parity k; omega
  -- facts about the list, once the weights are at most 8
  have facts (h8 : ∀ i, (k i).natAbs ≤ 8) : dOf 1 (profile k) = D ∧
      qOf 1 (profile k) = odds k ∧ (∑ i, vec k i ^ 4) = (D:ℝ)+eOf 1 (profile k) := by
    have hf : Fitting k (profile k) := profile_matches h8
    have h₁ : dOf 1 (profile k) = D := by
      have := hf.mass; rw [hD] at this; exact_mod_cast this.symm
    exact ⟨h₁,hf.odd.symm,by rw [hf.excess,h₁]⟩
  have small (h : D < 800) (i : Fin n) : (k i).natAbs ≤ 8 := by
    by_contra! hn
    have h₁ := weight_excess k i
    have h₂ : (9:ℝ) ≤ (k i).natAbs := by exact_mod_cast hn
    have h₃ : (D:ℝ) < 800 := by exact_mod_cast h
    have h₄ : (81:ℝ) ≤ ((k i).natAbs:ℝ)^2 := by nlinarith only [h₂]
    rw [hD] at hr h₁
    nlinarith only [h₁,h₃,hr,h₄]
  have eight (h : D < 800) : eOf 1 (profile k) ≤ 7*D := by
    have h₁ := (facts (small h)).2.2
    rw [hD,h₁] at hr
    have : (eOf 1 (profile k):ℝ) ≤ 7*D := by linarith only [hr]
    exact_mod_cast this
  by_cases h306 : D ≤ 306
  · have h8 := small (by omega)
    obtain ⟨h₁,h₂,-⟩ := facts h8
    refine full_zone (z := zoneLow D) (by norm_num) (by norm_num [zoneLow]) rfl
      (R.low D hD₀ h306 hpar) h8 hb ?_
    have := eight (by omega)
    constructor <;> simp only [zoneLow,h₁,h₂] <;> omega
  have hD₁ : 308 ≤ D := by omega
  have hdr (c : ℕ) (h : c ≤ D) : (c:ℝ) ≤ mass k := by rw [hD]; exact_mod_cast h
  have odd (q h : ℕ) (hq' : odds k = q) (hD' : D ≤ h) (hh : h < 800)
      (hc : Covered (zoneOdd q h) (zoneTest 20) noSkip 7) : Stable k 0.70 := by
    have h8 := small (by omega)
    obtain ⟨h₁,h₂,-⟩ := facts h8
    refine full_zone (z := zoneOdd q h) (by norm_num) (by norm_num [zoneOdd]) rfl hc h8 hb ?_
    have := eight (by omega)
    constructor <;> simp only [zoneOdd,h₁,h₂] <;> omega
  by_cases hq24 : odds k < 24
  · by_cases h2 : odds k = 2
    · by_cases h : 800 ≤ D
      · exact uniform_two hev (by exact_mod_cast hdr 800 h) h2 hr
      · exact odd 2 798 h2 (by omega) (by omega) R.two
    by_cases h4 : odds k = 4
    · by_cases h : 600 ≤ D
      · exact uniform_four hev (by exact_mod_cast hdr 600 h) h4 hr
      · exact odd 4 598 h4 (by omega) (by omega) R.four
    by_cases h6 : odds k = 6
    · by_cases h : 350 ≤ D
      · exact uniform_six hev (by exact_mod_cast hdr 350 h) h6 hr
      · exact odd 6 348 h6 (by omega) (by omega) R.six
    exact uniform_eight_to_twenty_two hev (by exact_mod_cast hdr 308 hD₁) (by omega) (by omega) hr
  have hq' : 24 ≤ odds k := by omega
  rcases le_total (4.2*mass k) (∑ i, vec k i ^ 4) with h42|h42
  · exact uniform_high hev (by exact_mod_cast hdr 308 hD₁) hq' h42 hr
  by_cases h398 : D ≤ 398
  · have h8 := small (by omega)
    obtain ⟨h₁,h₂,h₃⟩ := facts h8
    refine full_zone (z := zoneHigh D) (by norm_num) (by norm_num [zoneHigh]) rfl
      (R.high D hD₁ h398 hpar) h8 hb ?_
    have : 5*eOf 1 (profile k) ≤ 16*D := by
      rw [hD,h₃] at h42
      have : 5*(eOf 1 (profile k):ℝ) ≤ 16*D := by linarith only [h42]
      exact_mod_cast this
    constructor <;> simp only [zoneHigh,h₁,h₂] <;> omega
  have h400 : 400 ≤ D := by omega
  -- the largest weight
  obtain ⟨j,hj⟩ := hb
  obtain ⟨i,-,hmax⟩ := exists_max_image univ (fun i => (k i).natAbs) ⟨j,mem_univ j⟩
  let b := (k i).natAbs
  have hb3 : 3 ≤ b := hj.trans (hmax j (mem_univ j))
  have hb3' : (3:ℝ) ≤ b := by exact_mod_cast hb3
  have hle (l : Fin n) : |vec k l| ≤ (b:ℝ) := by
    rw [abs_vec]; exact_mod_cast hmax l (mem_univ l)
  have hat' : ∃ l, |vec k l| = (b:ℝ) := ⟨i,abs_vec k i⟩
  rcases le_total (∑ i, vec k i ^ 4) (2.1*mass k) with h21|h21
  · exact uniform_low hev (by exact_mod_cast hdr 400 h400) hb3' hle hat' h21
  have hw := weight_excess k i
  change (b:ℝ)^2*((b:ℝ)^2-1) ≤ _ at hw
  by_cases hs : 16*b^2 ≤ D
  · have hs' : 16*(b:ℝ)^2 ≤ mass k := by rw [hD]; exact_mod_cast hs
    rcases le_or_gt (61*(b:ℝ)^2) ((∑ i, vec k i ^ 4)-mass k) with hL|hL
    · exact uniform_middle hev hd hb3' hle hat' hq' hs' h21 h42 (.inl hL)
    have hb7 : b ≤ 7 := by
      by_contra! hn
      have hn' : (8:ℝ) ≤ b := by exact_mod_cast hn
      have h₆ : (64:ℝ) ≤ (b:ℝ)^2 := by nlinarith only [hn']
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h₆ 1) (sq_nonneg (b:ℝ))
      linarith only [hw,hL,h₆,this]
    have h8 (l : Fin n) : (k l).natAbs ≤ 8 := (hmax l (mem_univ l)).trans (by omega)
    obtain ⟨h₁,h₂,h₃⟩ := facts h8
    have hf : Fitting k (profile k) := profile_matches h8
    rw [hD,h₃] at hL h21 h42
    have e₁ : eOf 1 (profile k) < 61*b^2 := by
      have : (eOf 1 (profile k):ℝ) < 61*(b:ℝ)^2 := by linarith only [hL]
      exact_mod_cast this
    have e₂ : 11*D ≤ 10*eOf 1 (profile k) := by
      have : 11*(D:ℝ) ≤ 10*eOf 1 (profile k) := by linarith only [h21]
      exact_mod_cast this
    have e₃ : 5*eOf 1 (profile k) ≤ 16*D := by
      have : 5*(eOf 1 (profile k):ℝ) ≤ 16*D := by linarith only [h42]
      exact_mod_cast this
    have hB : 9 ≤ b^2 := by nlinarith only [hb3]
    refine (R.middle b hb3 hb7) (zoneMiddle_sound hb3 (zoneTest_settled (by norm_num)))
      (profile_length k) (by omega) ?_ ?_ ?_ k hf
    · have hB' : b^2 ≤ 7^2 := Nat.pow_le_pow_left hb7 2
      constructor <;> simp only [zoneMiddle,h₁,h₂] <;> omega
    · change 0 < ((profile k).drop (b-2+1)).sum
      exact hf.exists_over.mpr ⟨i,by change _ < b; omega⟩
    · rw [show b-1+1 = b by omega]
      by_contra hn
      obtain ⟨l,hl⟩ := hf.exists_over.mp (Nat.pos_of_ne_zero hn)
      exact absurd (hmax l (mem_univ l)) (not_le.mpr hl)
  · have hs' : (D:ℝ) < 16*(b:ℝ)^2 := by exact_mod_cast (not_le.mp hs)
    have hb7 : b ≤ 7 := by
      by_contra! hn
      have hn' : (8:ℝ) ≤ b := by exact_mod_cast hn
      rw [hD] at h42 hw
      have h₆ : (64:ℝ) ≤ (b:ℝ)^2 := by nlinarith only [hn']
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h₆ 1) (sq_nonneg (b:ℝ))
      linarith only [hw,hs',h42,h₆,this]
    have hb6 : 6 ≤ b := by
      by_contra! hn
      have : b^2 ≤ 5^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h8 (l : Fin n) : (k l).natAbs ≤ 8 := (hmax l (mem_univ l)).trans (by omega)
    obtain ⟨h₁,h₂,h₃⟩ := facts h8
    have hf : Fitting k (profile k) := profile_matches h8
    rw [hD,h₃] at h42
    have e₃ : 5*eOf 1 (profile k) ≤ 16*D := by
      have : 5*(eOf 1 (profile k):ℝ) ≤ 16*D := by linarith only [h42]
      exact_mod_cast this
    refine (R.big b hb6 hb7) (plain_sound (by norm_num [zoneBig]) (by norm_num))
      (profile_length k) (by omega) ?_ ?_ ?_ k hf
    · have hB' : b^2 ≤ 7^2 := Nat.pow_le_pow_left hb7 2
      constructor <;> simp only [zoneBig,h₁,h₂] <;> omega
    · change 0 < ((profile k).drop (b-2+1)).sum
      exact hf.exists_over.mpr ⟨i,by change _ < b; omega⟩
    · rw [show b-1+1 = b by omega]
      by_contra hn
      obtain ⟨l,hl⟩ := hf.exists_over.mp (Nat.pos_of_ne_zero hn)
      exact absurd (hmax l (mem_univ l)) (not_le.mpr hl)

end Halfspace.Two.Test.Full
