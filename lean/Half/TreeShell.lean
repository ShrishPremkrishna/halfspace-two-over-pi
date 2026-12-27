import Half.TreeLarge

/-! # The nearest even shell and its lower bound -/
namespace Halfspace.Two.Trees
open Real Finset
open Halfspace.G (entry)
noncomputable section
variable {n j t : ℕ} {a : Fin n → ℝ} {xs : Box} {s : Band}

/-- Threshold sets of a decreasing integer vector are initial intervals. -/
lemma initial {p : Fin n → Prop} [DecidablePred p] (hp : ∀ i l, i ≤ l → p l → p i)
    (i : Fin n) : p i ↔ i.val < (univ.filter p).card := by
  constructor
  · intro hi
    have hh : Iic i ⊆ univ.filter p := fun l hl =>
      mem_filter.mpr ⟨mem_univ _,hp l i (mem_Iic.mp hl) hi⟩
    simpa using card_le_card hh
  · contrapose!
    intro hi
    have hh : univ.filter p ⊆ Iio i := fun l hl =>
      mem_Iio.mpr (lt_of_not_ge fun h => hi (hp i l h (mem_filter.mp hl).2))
    simpa using card_le_card hh

lemma sorted_block {b : Fin n → ℤ} (hb : Antitone b) (hl : ∀ i, 0 ≤ b i)
    (hu : ∀ i, b i ≤ 2) (he : (∑ i, b i) % 2 = 0) :
    ∃ h k, h+k ≤ n ∧ k%2 = 0 ∧ b = pair n h k := by
  let H := univ.filter (fun i => 2 ≤ b i)
  let K := univ.filter (fun i => 1 ≤ b i)
  have hs : H ⊆ K := fun i hi => mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hi).2; omega⟩
  have hh := card_le_card hs
  have hk : K.card ≤ n := by simpa using card_le_univ K
  have h2 (i) : 2 ≤ b i ↔ i.val < H.card := initial (p := fun i => 2 ≤ b i)
    (fun _ _ hi hi' => hi'.trans (hb hi)) i
  have h1 (i) : 1 ≤ b i ↔ i.val < K.card := initial (p := fun i => 1 ≤ b i)
    (fun _ _ hi hi' => hi'.trans (hb hi)) i
  have hi (i) : b i = (if 2 ≤ b i then 1 else 0) + (if 1 ≤ b i then 1 else 0) := by
    have := hl i; have := hu i
    split_ifs <;> omega
  refine ⟨H.card,K.card-H.card,by omega,?_,?_⟩
  · have hsum : ∑ i, b i = (H.card:ℤ) + K.card := by
      rw [sum_congr rfl fun i _ => hi i,sum_add_distrib]
      simp [H,K]
    rw [hsum] at he
    omega
  · funext i
    rw [pair,Nat.add_sub_of_le hh,hi i]
    simp only [h1,h2]


def firstLo : Box → ℕ
  | [] => 0
  | (x,_)::_ => x

def basic (xs : Box) (t j : ℕ) (s : Band) :=
  let d := evalShell xs t j s.1
  if rounded j (firstLo xs) = 0 then min (j^2*Q) d else d

abbrev wide (xs : Box) (t j : ℕ) := 2 < rounded j (limit xs t)

def listedGap (xs : Box) (t j : ℕ) (s : Band) :=
  if wide xs t j then min s.2 (basic xs t j s) else basic xs t j s

def shellGap (xs : Box) (t j : ℕ) (s : Band) :=
  let v := listedGap xs t j s * Q
  if wide xs t j then min v (normGap j (lastMass j xs)) else v

lemma listedGap_le (xs : Box) (t j : ℕ) (s : Band) :
    listedGap xs t j s ≤ evalShell xs t j s.1 := by
  simp only [listedGap,basic]; split_ifs <;> omega

lemma shellGap_le (xs : Box) (t j : ℕ) (s : Band) :
    (shellGap xs t j s:ℝ)/↑(m^2:ℕ) ≤ (listedGap xs t j s:ℝ)/↑(Q*25:ℕ) := by
  have h : shellGap xs t j s ≤ listedGap xs t j s * Q := by
    simp only [shellGap]; split <;> omega
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) ?_
  norm_num [m,Q]
  linarith

lemma zero_case (hs : Fits a t 0 xs) (hn : xs.length ≤ n)
    (hz : Sel.nearest a (z j) = 0) : rounded j (firstLo xs) = 0 := by
  cases xs with
  | nil => simp [firstLo,rounded,Nat.div_eq_of_lt (show m < 2*m by decide)]
  | cons p xs =>
    obtain ⟨x,y⟩ := p
    rw [Fits] at hs
    have h := round_lower (j := j) hs.1
    have ho : 0 < n := by simp at hn; omega
    rw [entry,dite_eq_left ho] at h
    have hv : round (z j * a ⟨0,ho⟩) = 0 := congrFun hz ⟨0,ho⟩
    rw [hv] at h
    rw [firstLo]; omega

lemma wide_of_large (ha : Bad a) (hs : Fits a t 0 xs)
    (h : ∃ i, 2 < (Sel.nearest a (z j) i).natAbs) : wide xs t j := by
  obtain ⟨i,hi⟩ := h
  have hu := rounded_max (j := j) ha ((entry_anti ha (Nat.zero_le i.val)).trans hs.limit_le)
  simp only [atIndex, entry, dite_eq_left i.isLt, Fin.eta] at hu
  exact hi.trans_le hu

lemma excess_small {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ 2) :
    excess v ≤ 7 * mass v := by
  rw [excess_eq, mass, dot_self_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs (vec v i),Sel.vec_natAbs]
  have hi := h i
  interval_cases (v i).natAbs <;> norm_num

lemma shell_bound (ha : Bad a) (hs : Fits a t 0 xs) (hn : xs.length ≤ n)
    (hj : j ≤ 100) (hc : checkBand j s = true)
    (ht : wide xs t j → 2*j*t < 3*m) (hp : 0 < prodAt a j) :
    (shellGap xs t j s:ℝ)/↑(m^2:ℕ) ≤ Sel.distSq a (z j) := by
  let v := Sel.nearest a (z j)
  have heq : Sel.distSq a (z j) = (z j)^2 + mass v - 2*z j*dot a (vec v) := by
    rw [Sel.distSq_split ha.unit]
    unfold v; ring
  rw [heq]
  have he := Sel.positive_even (a := a) (z := z j) hp
  have h₁ := listedGap_le xs t j s
  by_cases hz : v = 0
  · have hd : listedGap xs t j s ≤ j^2*Q := by
      unfold listedGap basic
      rw [ite_eq_left (zero_case hs hn hz)]
      split <;> omega
    refine (shellGap_le xs t j s).trans ((div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hd) (by positivity)).trans ?_)
    simp [hz,mass,vec,dot,z,Q]
    ring_nf; exact le_rfl
  have hd : 0 < mass v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    rw [mass,dot_self_eq]
    apply sum_pos' (fun _ _ => sq_nonneg _)
    refine ⟨i,mem_univ _,sq_pos_of_ne_zero ?_⟩
    simpa [vec] using hi
  by_cases hm : ∀ i, (v i).natAbs ≤ 2
  · refine (shellGap_le xs t j s).trans ?_
    rcases le_or_gt (mass v) 40 with hu|hu
    · have hb : Antitone v := Sel.nearest_sorted ha.sorted (z_nn j)
      have h₀ : 0 ≤ v := Sel.nearest_nonneg ha.nonneg (z_nn j)
      obtain ⟨h,k,hk,he',hv⟩ := sorted_block hb h₀ (fun i => by have := hm i; omega) he
      rw [hv,pair_mass hk] at hd hu
      have hd' : 0 < 4*h+k := by exact_mod_cast hd
      have hu' : 4*h+k ≤ 40 := by exact_mod_cast hu
      rw [hv]
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) (by positivity)).trans
        (small_eval ha hs hk hd' hu' he' hc)
    · exact listed_eval ha hj hc hd he (coarse_listed he (excess_small hm) (.inl hu))
        (h₁.trans (eval_base _ _ _ _)) (fun h => False.elim (hu.not_ge h))
  push Not at hm
  have hw := wide_of_large ha hs hm
  rcases le_or_gt (excess v) (7*mass v) with hx|hx
  · refine (shellGap_le xs t j s).trans (listed_eval ha hj hc hd he
      (coarse_listed he hx (.inr hm)) (h₁.trans (eval_base _ _ _ _)) ?_)
    intro _
    rw [listedGap,ite_eq_left hw]
    exact min_le_left _ _
  · have hn' := norm_bound ha (hs.mass_le ha hn (ht hw) hp hx) j
    rw [shellGap,ite_eq_left hw]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)).trans hn'

end
end Halfspace.Two.Trees
