import Half.ListDrift
import Half.Flat

/-! # Scalar multiples of finite blocks

The two-weight rows used at half scale are parameters. Their certificates
belong to the maximum-two list. -/
namespace Halfspace.Two.Test
open Finset Real
variable {n : ℕ} {k l : Fin n → ℤ} {r s : ℝ}

theorem stable_scale {c : ℝ} (hc : 0 < c) (h : vec k = c • vec l)
    (hs : Stable l s) (hr : 0 ≤ r) (hle : r ≤ c * s) : Stable k r := by
  intro w ho hw hf
  have he : c • (vec l + c⁻¹ • w) = vec k + w := by
    rw [smul_add, ← h, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hstrict : Strict (vec l + c⁻¹ • w) := by
    intro x hx
    apply hf x
    rw [← he,lin_smul,hx,mul_zero]
  rw [← he,W_smul _ hc]
  apply hs _ _ _ hstrict
  · rw [h,dot_smul_left] at ho
    rw [dot_smul_right,(mul_eq_zero.mp ho).resolve_left hc.ne',mul_zero]
  · rw [dot_smul_left,dot_smul_right,← mul_assoc,← sq,inv_pow,inv_mul_eq_div,
      div_le_iff₀ (by positivity),mul_comm]
    exact hw.trans (by simpa [mul_pow] using pow_le_pow_left₀ hr hle 2)

private lemma absent {j : ℕ} (h : multiplicity k j = 0) (i : Fin n) :
    (k i).natAbs ≠ j := by
  intro he
  have hm : i ∈ univ.filter fun i => (k i).natAbs = j := by simp [he]
  rw [card_eq_zero.mp h] at hm
  exact notMem_empty _ hm

theorem halve_contact {a b m t : ℕ} (h : Two.Matches k ⟨0,a,0,b,0,m⟩)
    (hs : ∀ l : Fin n → ℤ, Two.Matches l ⟨a,b,0,0,0,t⟩ → Stable l ((t:ℝ)/1000))
    (hle : m ≤ 2*t) : Stable k ((m:ℝ)/1000) := by
  obtain ⟨hmax,h₁,h₂,h₃,h₄,h₅⟩ := h
  let l := fun i => k i / 2
  have he (i : Fin n) : k i = 2 * l i := by
    have := hmax i
    have := absent h₁ i
    have := absent h₃ i
    have := absent h₅ i
    unfold l
    omega
  have ha (i : Fin n) : (k i).natAbs = 2 * (l i).natAbs := by
    rw [he,Int.natAbs_mul]; rfl
  have hl (i : Fin n) : (l i).natAbs ≤ 2 := by have := hmax i; rw [ha] at this; omega
  have hc (j : ℕ) : multiplicity l j = multiplicity k (2*j) := by
    simp only [multiplicity, ha, Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)]
  have hz (j : ℕ) (hj : 2 < j) : multiplicity l j = 0 := by
    apply card_eq_zero.mpr
    ext i
    simp [ne_of_lt ((hl i).trans_lt hj)]
  have hm : Two.Matches l ⟨a,b,0,0,0,t⟩ :=
    ⟨fun i => (hl i).trans (by decide), (hc 1).trans h₂, (hc 2).trans h₄,
      hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)⟩
  apply stable_scale (c := 2) (by norm_num) _ (hs l hm) (by positivity)
  · have he' : (m:ℝ) ≤ 2*t := by exact_mod_cast hle
    linarith
  · funext i
    simp [vec, he i]

theorem triple_pair (h : Two.Matches k ⟨0,0,2,0,0,600⟩) : Stable k (600/1000) := by
  apply reflect_stable
  let w := fun i => (k i).natAbs
  let l := block fun i => w i / 3
  have hw : Matches w [(3,2)] := matches_row h
  have hs (i : Fin n) : w i = 0 ∨ w i = 3 := by
    by_cases hz : w i = 0
    · exact Or.inl hz
    have hm := hw.type_mem i
    simpa [types,hz] using hm
  have he : vec (block w) = (3 : ℝ) • vec l := by
    funext i
    rcases hs i with h|h <;> norm_num [l,vec,block,h]
  have hd : 0 < mass l := by
    have ha := hw.energy_eq
    rw [mass,he,dot_smul_left,dot_smul_right] at ha
    norm_num [energy,groupSum] at ha
    unfold mass
    linarith
  have hp : (∑ i, l i) % 2 = 0 := by
    have ht := hw.sum_all (fun a => ((a/3:ℕ):ℤ)) (by norm_num)
    change (∑ i, ((w i/3:ℕ):ℤ)) % 2 = 0
    rw [ht]; norm_num [groupSum]
  have hf : flat l := by
    intro i
    rcases hs i with h|h <;> norm_num [l,block,h]
  exact stable_scale (by norm_num) he (flat_stable l hd hp hf) (by norm_num) (by norm_num)

theorem triple_pair_two (h : Two.Matches k ⟨0,1,2,0,0,600⟩) : Stable k (600/1000) := by
  have hh := drift_contact (t := 1000000000) (u := 1206045379) h (by decide +kernel)
  norm_num at hh ⊢
  exact hh

end Halfspace.Two.Test
