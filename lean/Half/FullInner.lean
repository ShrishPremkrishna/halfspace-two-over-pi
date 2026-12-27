import Half.TestShiftCheck
import Half.TestAggregates
import Half.TestFitInt
import Half.FullLaw
import Half.FullArc

/-! # The shifted product of one block: inner table and outer cells

The inner table only uses the two- and four-coordinate prices, never the
number of ones, so it also serves blocks with few odd entries. -/
namespace Halfspace.Two.Test.Full
open Finset Real intervalIntegral
noncomputable section
variable {n : ℕ} {b v : Fin n → ℝ} {s : ShiftSpec}

lemma _root_.Halfspace.Two.Test.ShiftData.cell {cap : Bool} {H V x y z D t : ℝ} (h : ShiftData b v H V cap)
    (hx : 0 ≤ x) (hl : x ≤ t) (hu : t ≤ y) (hy : y ≤ 7) (hz : 0 ≤ z) (hz' : z ≤ 3.6)
    (ht : WindowTest cap H V 0 x y z D) : window b v z t ≤ exp (-D/2) := by
  apply window_bound (hx.trans hl)
  intro r hr
  by_cases hp : 0 < wave b v z r
  · have hD : D ≤ distanceSq (r • b + z • v) := by
      rcases ht with ht|ht
      · have h₀ : max 0 (x*0-z) = 0 := max_eq_left (by linarith)
        rw [h₀] at ht
        exact ht.trans (by rw [zero_pow (by decide)]; exact dot_self_nonneg _)
      · exact h.region hx (hr.symm ▸ hl) (hr.symm ▸ hu) hy hz hz' ht hp
    exact (le_abs_self _).trans ((distance_bound _).trans (exp_le_exp.mpr (by linarith only [hD])))
  exact (le_of_not_gt hp).trans (exp_pos _).le

/-- Every initial part of the inner range has shifted area at most a. -/
def Reach (s : ShiftSpec) (x stop a : ℤ) : Prop :=
  ∀ {m : ℕ} {b v : Fin m → ℝ}, ShiftData b v (micro s.H) (micro s.V) s.cap →
    ∀ X : ℝ, micro x ≤ X → X ≤ micro stop →
      (∫ t in micro x..X, window b v (micro s.z) t) ≤ atto a

lemma atto_nonneg {a : ℤ} (h : 0 ≤ a) : 0 ≤ atto a := by unfold atto; positivity

lemma windows_nonneg {stop : ℤ} (l : List (ℤ × ℤ)) {x a : ℤ}
    (hc : windows s stop l x a = true) : 0 ≤ a := by
  induction l generalizing x a with
  | nil => exact (of_decide_eq_true hc).2
  | cons p l ih =>
    obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨h,_,hd,_⟩ := window_valid hw
    have he := upperExp_valid hd
    have hp : 0 ≤ upperExp p.2 := by
      have := (exp_pos (-(pico p.2)/2)).le.trans he
      unfold pico at this
      by_contra! hn
      have hn' : (upperExp p.2 : ℝ) < 0 := by exact_mod_cast hn
      linarith
    have := ih hr
    have hc : 0 ≤ costUnit x p.1 p.2 := mul_nonneg (sub_nonneg.mpr h) hp
    omega

lemma reach_of_windows {x stop a : ℤ} (l : List (ℤ × ℤ)) (hw₀ : s.W = 0)
    (hz : 0 ≤ s.z) (hz' : s.z ≤ 3600000) (hx : 0 ≤ x)
    (hc : windows s stop l x a = true) : Reach s x stop a := by
  intro m b v h X hX hX'
  have z₀ : 0 ≤ micro s.z := by unfold micro; positivity
  have z₁ : micro s.z ≤ 3.6 := by
    have : (s.z:ℝ) ≤ 3600000 := by exact_mod_cast hz'
    unfold micro; linarith
  induction l generalizing x a with
  | nil =>
    obtain ⟨rfl,ha⟩ := of_decide_eq_true hc
    rw [le_antisymm hX' hX,integral_same]
    exact atto_nonneg ha
  | cons p l ih =>
    obtain ⟨y,D⟩ := p
    obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hxy,hy,hd,ht⟩ := window_valid hw
    rw [hw₀,show micro 0 = 0 by norm_num [micro]] at ht
    have x₀ : 0 ≤ micro x := by unfold micro; positivity
    have hy' : micro y ≤ 7 := by
      have : (y:ℝ) ≤ 7000000 := by exact_mod_cast hy
      unfold micro; linarith
    have hxy' : micro x ≤ micro y := div_le_div_of_nonneg_right (by exact_mod_cast hxy) (by norm_num)
    have hf := continuous_window b v (micro s.z)
    have hstep (Y : ℝ) (h₁ : micro x ≤ Y) (h₂ : Y ≤ micro y) :
        (∫ t in micro x..Y, window b v (micro s.z) t) ≤ atto (costUnit x y D) := by
      refine (integral_mono_on h₁ (hf.intervalIntegrable _ _)
        (intervalIntegrable_const (c := exp (-(pico D)/2))) fun t htx =>
          h.cell x₀ htx.1 (htx.2.trans h₂) hy' z₀ z₁ ht).trans ?_
      rw [integral_const,smul_eq_mul]
      refine (mul_le_mul (sub_le_sub_right h₂ _) (upperExp_valid hd) (exp_pos _).le
        (sub_nonneg.mpr hxy')).trans_eq ?_
      unfold costUnit micro pico atto
      push_cast
      ring
    rcases le_total X (micro y) with hle|hle
    · refine (hstep X hX hle).trans ?_
      have := windows_nonneg l hr
      unfold atto
      gcongr
      omega
    · rw [← integral_add_adjacent_intervals (hf.intervalIntegrable (micro x) (micro y))
        (hf.intervalIntegrable _ _)]
      refine (add_le_add (hstep _ hxy' le_rfl) (ih (hx.trans hxy) hr hle)).trans_eq ?_
      unfold atto
      push_cast
      ring

structure InnerEntry (s : ShiftSpec) (stop : ℕ) : Prop where
  lo : 0 ≤ s.z
  uncapped : s.cap = false
  J : 0 ≤ s.J
  reach : ∃ a : ℤ, Reach s 0 stop a ∧ 798*a ≤ 1000000000000000*s.J

def innerGuard (s : ShiftSpec) (stop : ℕ) (a : ℤ) (l : List (ℤ × ℤ)) : Bool :=
  decide (s.W = 0 ∧ 0 ≤ s.z ∧ s.z ≤ 3600000 ∧ s.cap = false ∧ 0 ≤ s.J ∧
    798*a ≤ 1000000000000000*s.J) && windows s stop l 0 a

lemma innerEntry {stop : ℕ} {a : ℤ} (l : List (ℤ × ℤ)) (h : innerGuard s stop a l = true) :
    InnerEntry s stop := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hW,hz,hz',hc,hJ,ha⟩ := of_decide_eq_true h₁
  exact ⟨hz,hc,hJ,a,reach_of_windows l hW hz hz' le_rfl h₂,ha⟩

lemma InnerEntry.bound {stop : ℕ} (h : InnerEntry s stop)
    (hd : ShiftData b v (micro s.H) (micro s.V) s.cap) {X : ℝ} (hX : 0 ≤ X)
    (hX' : X ≤ micro stop) :
    (∫ t in (0:ℝ)..X, window b v (micro s.z) t) ≤ micro s.J*area := by
  obtain ⟨a,hr,ha⟩ := h.reach
  have h₀ : micro 0 = 0 := by norm_num [micro]
  have h₁ := hr hd X (by rw [h₀]; exact hX) hX'
  rw [h₀] at h₁
  refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (show (1000:ℝ)/798 ≤ area from ?_)
    (by have := h.J; unfold micro; positivity : 0 ≤ micro s.J)))
  · have h₂ : 798*(a:ℝ) ≤ 1000000000000000*s.J := by exact_mod_cast ha
    unfold atto micro
    linarith only [h₂]
  · apply le_of_sq_le_sq _ area_pos.le
    rw [area,sq_sqrt (by positivity)]
    linarith only [pi_gt_d6]

variable {k : Fin n → ℤ}

lemma window_flip (b v : Fin n → ℝ) (z t : ℝ) :
    window b v z t = (phi (t • b + z • v)+phi (t • b + z • (-v)))/2 := by
  have hneg (u : Fin n → ℝ) : phi (-u) = phi u := by simp [phi]
  unfold window wave
  rw [neg_smul,show -(t • b)+z • v = -(t • b+z • (-v)) by rw [smul_neg]; abel,hneg]

lemma window_tolled (hd : 0 < mass k) (hv : dot v v = 1) {Z : ℕ} {ss : List ℕ}
    {l : List (ℕ × ℕ)} (hl : looks Z ss l = true) :
    Tolled k l fun t => window (unitBlock k) v ((Z:ℝ)/100) (√(mass k)*t) := by
  intro t G hG
  have hx : (√(mass k)*t) • unitBlock k = t • vec k := by
    change _ • ((√(mass k))⁻¹ • vec k) = _
    rw [smul_smul,mul_comm _ t,mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr hd).ne',mul_one]
  have hz : 0 ≤ (Z:ℝ)/100 := by positivity
  have he := look_valid hl hG
  have hh (u : Fin n → ℝ) (hu : dot u u = 1) :=
    (le_abs_self _).trans ((shift_gaussian (t • vec k) hu hz).trans he)
  dsimp only
  rw [window_flip,hx]
  linarith only [hh v hv,hh (-v) (by simpa [dot] using hv)]

theorem arc_shift {w : Fin n → ℕ} {ms ss : List ℕ} {l : List (ℕ × ℕ)} {cs : Cells}
    {Z stop X d : ℕ} (hw : Matches w (groupsOf 1 ms)) (he : EvenForm (block w))
    (hdm : mass (block w) = d) (hd : 0 < d) (hs : InnerEntry s stop) (hz : s.z = 10000*(Z:ℤ))
    (hX : X = stop*stop) (hl : looks Z ss l = true) (hc : cellsOk 0 cs = true)
    (h : ShiftData (unitBlock (block w)) v (micro s.H) (micro s.V) s.cap) :
    shifted (block w) v ((Z:ℝ)/100) ≤
      micro s.J + √d*(arcsFrom l ms d X 0 cs : ℝ)/1000000000000/area := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < mass (block w) := by rw [hdm]; exact hd'
  have hzz : micro s.z = (Z:ℝ)/100 := by unfold micro; rw [hz]; push_cast; ring
  let g := window (unitBlock (block w)) v ((Z:ℝ)/100)
  have hg : Continuous g := continuous_window _ _ _
  have hf : Continuous fun t => g (√(mass (block w))*t) := by fun_prop
  obtain ⟨t₀,h₀,h₁,h₂,h₃⟩ := arcsFrom_bound (X := X) (d := d) hw hf (window_tolled hp h.dir hl) hc
    (by simp)
  have hr := sqrt_pos.mpr hp
  have hin : √(mass (block w))*t₀ ≤ micro stop := by
    apply le_of_sq_le_sq _ (by unfold micro; positivity)
    rw [mul_pow,sq_sqrt hp.le,hdm]
    rw [hX] at h₂
    unfold micro
    push_cast at h₂ ⊢
    linarith only [h₂]
  have hi := hs.bound h (mul_nonneg hr.le h₀) hin
  rw [hzz] at hi
  have ho : (∫ t in √(mass (block w))*t₀..√(mass (block w))*(π/2), g t) ≤
      √d*(arcsFrom l ms d X 0 cs : ℝ)/1000000000000 := by
    have hh := integral_comp_mul_left (a := t₀) (b := π/2) g hr.ne'
    rw [hh,smul_eq_mul] at h₃
    rw [inv_mul_le_iff₀ hr,hdm] at h₃
    rw [hdm,mul_div_assoc]
    exact h₃
  apply le_of_mul_le_mul_right _ area_pos
  rw [← normalized_shift hp he,add_mul,div_mul_cancel₀ _ area_pos.ne']
  change (∫ t in (0:ℝ)..√(mass (block w))*(π/2), g t) ≤ _
  rw [← integral_add_adjacent_intervals (hg.intervalIntegrable 0 (√(mass (block w))*t₀))
    (hg.intervalIntegrable _ _)]
  exact add_le_add hi ho

end
end Halfspace.Two.Test.Full
