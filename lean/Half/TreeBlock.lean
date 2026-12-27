import Half.TreeCaps

/-! # The block rejection test and the noncontact score bound -/
namespace Halfspace.Two.Trees
open Finset Real
open Halfspace.G (headSum entry)
noncomputable section

def capOK (d r c : ℕ) : Bool :=
  decide (0 < c ∧ d^2 * Q^2 * 1000000 ≤ c^2 * (1000000*d+r^2))

variable {n h k t d r c : ℕ} {a : Fin n → ℝ} {xs : Box} {v : Fin n → ℤ}

lemma capOK_sound (hc : capOK d r c = true) :
    0 < coord c ∧ (d:ℝ)^2 ≤ (coord c)^2 * (d + ((r:ℝ)/1000)^2) := by
  rw [capOK,decide_eq_true_eq] at hc
  have h : (d:ℝ)^2 * (Q:ℝ)^2 * 1000000 ≤ (c:ℝ)^2 * (1000000*d+(r:ℝ)^2) := by
    exact_mod_cast hc.2
  have hp := hc.1
  constructor
  · exact div_pos (by positivity) Qpos
  · unfold coord
    have := Qpos
    field_simp
    linarith only [h]

lemma Bad.score_lt (ha : Bad a) (hm : mass v = d) (hd : 0 < d)
    (he : (∑ i, v i) % 2 = 0) (hl : Listed upperContacts v ((r:ℝ)/1000))
    (hc : capOK d r c = true) : dot a (vec v) < coord c := by
  by_contra! h
  obtain ⟨hp,hq⟩ := capOK_sound hc
  refine ha.missed ⟨v,(r:ℝ)/1000,by rw [hm]; positivity,he,by positivity,hl,hp.trans_le h,?_⟩
  rw [hm]
  exact hq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h 2) (by positivity))

lemma Bad.pair_lt (ha : Bad a) (hn : h+k ≤ n) (he : k%2 = 0)
    (hd : 0 < 4*h+k) (hu : 4*h+k ≤ 160)
    (hc : capOK (4*h+k) (pairRad h k) c = true) : G.score a h k < coord c := by
  have hm : mass (pair n h k) = ((4*h+k:ℕ):ℝ) := by rw [pair_mass hn]; push_cast; rfl
  have hp : (∑ i, pair n h k i) % 2 = 0 := by rw [pair_sum hn]; omega
  have hs := ha.score_lt hm hd hp (pair_listed hn he hu) hc
  rwa [vec_pair,G.Cert.dot_block _ hn] at hs

/-- The low byte counts twos and the next counts ones. -/
def block (xs : Box) (code : ℕ) : Bool :=
  let h := code%256
  let k := code/256
  decide (h+k ≤ xs.length ∧ k%2 = 0 ∧ 0 < 4*h+k ∧ 4*h+k ≤ 160) &&
    capOK (4*h+k) (pairRad h k) (lowerTotal h xs + lowerTotal (h+k) xs)

theorem block_safe {cut : Bool} (hc : block xs c = true) (t : ℕ) : Safe xs t cut := by
  intro n a ha _ hn hs
  simp only [block,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hh,he,hd,hu⟩,hc⟩ := hc
  have hl := ha.pair_lt (hh.trans hn) he hd hu hc
  have hg := add_le_add (hs.lower ha (c%256)) (hs.lower ha (c%256+c/256))
  simp only [coord,zero_add,← add_div,← Nat.cast_add] at hg
  exact hl.not_ge hg

end
end Halfspace.Two.Trees
