import Half.TestMassTail
import Half.TestShiftCheck
import Half.TestCancel

/-! # Merged mass and absolute moment from a shift table entry -/
namespace Halfspace.Two.Test
open Real intervalIntegral
noncomputable section
variable {n : ℕ} {k k' : Fin n → ℤ} {w : Fin n → ℝ} {a c K p : ℝ}

lemma inner_mass_bound (ha : 0 < a) (hk : 0 ≤ K) (hw : dot w w = 1)
    (hK : ∑ i, w i ^ 4 ≤ K) (hx : ∀ i, a*|w i| ≤ 1.57) :
    (1-K/2)*area - bell a/a ≤ ∫ t in (0:ℝ)..a, phi (t • w) := by
  have hf : Continuous fun t => K/6 * (t^4 * bell t) := by fun_prop
  have hg : Continuous fun t => bell t - K/6 * (t^4 * bell t) := bell_cont.sub hf
  refine le_trans ?_ (integral_mono_on ha.le (hg.intervalIntegrable _ _)
    ((continuous_phi w).intervalIntegrable _ _) (fun t ht =>
      mass_inner hw hK (fun i => by
        rw [abs_mul,abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (hx i))))
  rw [integral_sub (bell_cont.intervalIntegrable _ _) (hf.intervalIntegrable _ _),integral_const_mul]
  have h := (moments ha.le).2.1
  unfold truncated at h
  linarith only [bell_lower ha,mul_le_mul_of_nonneg_left h hk]

def MassTest (k : Fin n → ℤ) (c p : ℝ) : Prop :=
  ∃ a K : ℝ, 0 < a ∧ a ≤ endpointX k ∧ 0 ≤ K ∧
    (∑ i, unitBlock k i ^ 4 ≤ K) ∧ (∀ i, a*|unitBlock k i| ≤ 1.57) ∧
    p ≤ 1-K/2-0.798*(bell a/a + bell (a*c)/(a*c*c))

lemma unit_self (hd : 0 < mass k) : dot (unitBlock k) (unitBlock k) = 1 :=
  hat_self (fun he => hd.ne' (by simp [mass,he]))

theorem MassTest.lower (h : MassTest k c p) (he : EvenForm k) (hd : 0 < mass k)
    (hr : Retained (unitBlock k) c (endpointX k)) (hc : 0 < c) :
    p ≤ normFactor k * prob k := by
  obtain ⟨a,K,ha,hb,hk,hK,hx,hp⟩ := h
  have h₁ := inner_mass_bound ha hk (unit_self hd) hK hx
  have h₂ := hr.mass_tail ha hb hc (unit_self hd)
  have h₃ : 1 ≤ 0.798 * area := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) area_pos.le)
    rw [mul_pow,area,sq_sqrt (by positivity)]
    linarith only [pi_gt_d6]
  have h₄ : 0 ≤ bell a/a + bell (a*c)/(a*c*c) := by unfold bell; positivity
  have h₅ := add_le_add h₁ h₂
  have hf := continuous_phi (unitBlock k)
  rw [integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    normalized_phi hd he] at h₅
  apply le_of_mul_le_mul_right _ area_pos
  linarith only [h₅,mul_le_mul_of_nonneg_right hp area_pos.le,mul_le_mul_of_nonneg_right h₃ h₄]

structure TableEntry (s : ShiftSpec) : Prop where
  checked : ∃ a : ℤ, Covers s 0 7000000 a ∧ endShift s a = true

structure Fits (k : Fin n → ℤ) (s : ShiftSpec) : Prop where
  stop : 7 ≤ endpointX k
  retained : Nonempty (Retained (unitBlock k) (micro s.W) (endpointX k))
  pair : PriceCap (unitBlock k) 2 (micro s.H)
  many : PriceCap (unitBlock k) 4 (micro s.V)

lemma Fits.shift {s : ShiftSpec} (h : Fits k s) (ht : TableEntry s)
    (he : EvenForm k) (hd : 0 < mass k) (v : Fin n → ℝ) (ho : dot (vec k) v = 0)
    (hv : dot v v = 1) (hn : s.cap = true → Narrow v) :
    shifted k v (micro s.z) ≤ micro s.J := by
  obtain ⟨a,hc,hg⟩ := ht.checked
  obtain ⟨hr⟩ := h.retained
  exact checked_shift he hd h.stop hc hg hr ⟨unit_self hd,hv,
    by rw [unitBlock,hat_dot,ho,mul_zero],fun m hm => by
      simpa [hm] using h.pair.project m hm.ge,h.many,hn⟩

theorem cancel_of_entry {s : ShiftSpec} {r z : ℝ} (ht : TableEntry s)
    (he : EvenForm k') (hd : 0 < mass k') (hf : Fits k' s)
    (hm : MassTest k' (micro s.W) p) (hp : 0 < p) (hs : 0 < micro s.z)
    (hn : s.cap = false) (hr : 0 ≤ r) (hb : mass k' ≤ r^2 * mass k)
    (hz : 2*r*z*(0.725*micro s.z) ≤ p-micro s.J) :
    CancelTest k k' z := by
  obtain ⟨_,_,hg⟩ := ht.checked
  obtain ⟨hw⟩ := hf.retained
  exact ⟨hd,p,micro s.J,micro s.z,r,hp,hs,hr,hb,hz,
    hm.lower he hd hw (endShift_valid hg).1,
    fun v ho hv => hf.shift ht he hd v ho hv (by simp [hn])⟩

end
end Halfspace.Two.Test
