import Half.TestOuterDrift
import Half.TestWindowInt
import Half.TestTailTable
import Half.TestAggregates

/-! # The outer arcs of a shifted product, block by block

A cell of frequencies carries, for each weight a, a lower bound for the
squared distance of at to the multiples of π. Summing over the block
bounds the shifted product on the cell. Units are millionths. -/
namespace Halfspace.Two.Test.Full
open Finset Real intervalIntegral

/-- Multiplicities of the weights a, a+1, ... -/
def groupsOf : ℕ → List ℕ → Groups
  | _, [] => []
  | a, m::ms => bif Nat.beq m 0 then groupsOf (a+1) ms else (a,m)::groupsOf (a+1) ms

def toll : List ℕ → List ℕ → ℕ
  | m::ms, c::cs => m*c + toll ms cs
  | _, _ => 0

lemma groupsOf_ge (l : List ℕ) (b : ℕ) : ∀ p ∈ groupsOf b l, b ≤ p.1 := by
  induction l generalizing b with
  | nil => simp [groupsOf]
  | cons m l ih =>
    intro p hp
    rw [groupsOf] at hp
    cases hb : Nat.beq m 0 with
    | true => rw [hb] at hp; exact (Nat.le_succ b).trans (ih _ p hp)
    | false =>
      rw [hb] at hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact le_rfl
      · exact (Nat.le_succ b).trans (ih _ p hp)

lemma toll_eq (ms cs : List ℕ) (a : ℕ) :
    toll ms cs = groupSum (groupsOf a ms) fun x => cs.getD (x-a) 0 := by
  induction ms generalizing cs a with
  | nil => simp [toll,groupsOf,groupSum]
  | cons m ms ih =>
    have hshift (c : ℕ) (cs : List ℕ) :
        groupSum (groupsOf (a+1) ms) (fun x => (c::cs).getD (x-a) 0) =
          groupSum (groupsOf (a+1) ms) fun x => cs.getD (x-(a+1)) 0 := by
      unfold groupSum
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have h := groupsOf_ge _ _ p hp
      dsimp only
      rw [show p.1-a = (p.1-(a+1))+1 by omega]
      rfl
    cases cs with
    | nil => simp [toll,groupSum]
    | cons c cs =>
      rw [toll,ih cs (a+1),← hshift c,groupsOf]
      cases hb : Nat.beq m 0 with
      | true => simp [Nat.eq_of_beq_eq_true hb]
      | false => simp [groupSum]

/-- Distance of [a lo, a hi] from the multiples of π, zero when it meets one. -/
def nearInt (a lo hi : ℕ) : ℕ :=
  min (a*lo-a*lo/3141593*3141593) ((a*lo/3141593+1)*3141592-a*hi)

def costs (lo hi : ℕ) : List ℕ := (List.range 8).map fun i => nearInt (i+1) lo hi ^ 2/1000000

abbrev Cells := List (ℕ × List ℕ)

def cellsOk : ℕ → Cells → Bool
  | lo, [] => decide (1570797 ≤ lo)
  | lo, (hi,cs)::l => decide (lo ≤ hi ∧ cs = costs lo hi) && cellsOk hi l

noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {w : Fin n → ℕ} {v : Fin n → ℝ}

lemma dpi_lower {y c : ℝ} (j : ℤ) (h₁ : c ≤ y-π*j) (h₂ : c ≤ π*(j+1)-y) : c ≤ dpi y := by
  unfold dpi
  rcases le_or_gt (round (y/π)) j with h|h
  · have hr : ((round (y/π) : ℤ) : ℝ) ≤ j := by exact_mod_cast h
    exact le_trans (by linarith only [h₁,mul_le_mul_of_nonneg_left hr pi_pos.le]) (le_abs_self _)
  · have hr : (j:ℝ)+1 ≤ (round (y/π) : ℤ) := by exact_mod_cast h
    exact le_trans (by linarith only [h₂,mul_le_mul_of_nonneg_left hr pi_pos.le]) (neg_le_abs _)

lemma nearInt_valid {a lo hi : ℕ} {t : ℝ} (hl : micro lo ≤ t) (hh : t ≤ micro hi) :
    (nearInt a lo hi : ℝ)/1000000 ≤ dpi (t*a) := by
  let j := a*lo/3141593
  have h : nearInt a lo hi = 0 ∨ (nearInt a lo hi + j*3141593 ≤ a*lo ∧
      nearInt a lo hi + a*hi ≤ (j+1)*3141592) := by
    change min _ _ = 0 ∨ (min _ _ + _ ≤ _ ∧ min _ _ + _ ≤ _)
    omega
  rcases h with h|⟨h₁,h₂⟩
  · rw [h]; simpa using dpi_nonneg _
  have h₁' : (nearInt a lo hi : ℝ) + j*3141593 ≤ a*lo := by exact_mod_cast h₁
  have h₂' : (nearInt a lo hi : ℝ) + a*hi ≤ (j+1)*3141592 := by exact_mod_cast h₂
  unfold micro at hl hh
  push_cast at hl hh
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have b₁ := mul_le_mul_of_nonneg_left hl ha
  have b₂ := mul_le_mul_of_nonneg_left hh ha
  have p₁ := mul_le_mul_of_nonneg_right pi_lt_d6.le hj
  have p₂ := mul_le_mul_of_nonneg_right pi_gt_d6.le (show 0 ≤ (j:ℝ)+1 by positivity)
  apply dpi_lower (j:ℤ)
  · push_cast; linarith only [h₁',b₁,p₁]
  · push_cast; linarith only [h₂',b₂,p₂]

lemma toll_valid {ms : List ℕ} {lo hi : ℕ} {t : ℝ} (hw : Matches w (groupsOf 1 ms))
    (hl : micro lo ≤ t) (hh : t ≤ micro hi) :
    (toll ms (costs lo hi) : ℝ)/1000000 ≤ distanceSq (t • vec (block w)) := by
  let f := fun x : ℕ => if x = 0 then 0 else (costs lo hi).getD (x-1) 0
  have he : toll ms (costs lo hi) = ∑ i, f (w i) := by
    rw [hw.sum_all f (by simp [f]),toll_eq ms _ 1]
    unfold groupSum
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have := groupsOf_ge _ _ p hp
    simp [f,show p.1 ≠ 0 by omega]
  rw [he,distance_eq,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro i _
  change _ ≤ dpi (t*vec (block w) i)^2
  change _ ≤ dpi (t*((w i : ℤ) : ℝ))^2
  rw [Int.cast_natCast]
  unfold f
  split
  · simp [sq_nonneg]
  · rename_i hi0
    by_cases h8 : w i ≤ 8
    · have hg : (costs lo hi).getD (w i-1) 0 = nearInt (w i) lo hi ^ 2/1000000 := by
        unfold costs
        have : w i-1 < 8 := by omega
        rw [List.getD_eq_getElem _ _ (by simpa using this)]
        simp [Nat.sub_add_cancel (show 1 ≤ w i by omega)]
      rw [hg]
      have h₁ := nearInt_valid (a := w i) hl hh
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
      refine le_trans ?_ h₂
      have h₃ : ((nearInt (w i) lo hi ^ 2/1000000 : ℕ) : ℝ) ≤
          (nearInt (w i) lo hi : ℝ)^2/1000000 := by exact_mod_cast Nat.cast_div_le
      rw [div_pow]
      linarith only [h₃]
    · rw [List.getD_eq_default _ _ (by simp [costs]; omega)]
      simp [sq_nonneg]

/-- Steps (G,e): once the squared distance reaches G, the product is at most e. -/
def look : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1000000
  | p::l, G => bif Nat.ble p.1 G then p.2 else look l G

/-- The thresholds are G = 100 s², s in hundredths. -/
def looks (Z : ℕ) (ss : List ℕ) (l : List (ℕ × ℕ)) : Bool :=
  decide (l = ss.map fun s => (100*s^2,(upperExp (100000000*((s-Z:ℕ):ℤ)^2)/1000000+1).toNat)) &&
    ss.all fun s => decide (Z ≤ s)

lemma look_valid {Z : ℕ} {ss : List ℕ} {l : List (ℕ × ℕ)} (h : looks Z ss l = true)
    {G : ℕ} {D : ℝ} (hG : (G:ℝ)/1000000 ≤ D) :
    bell (max 0 (√D-(Z:ℝ)/100)) ≤ (look l G : ℝ)/1000000 := by
  obtain ⟨hq,h₂⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := of_decide_eq_true hq
  clear h hq
  subst h₁
  induction ss with
  | nil =>
    change exp _ ≤ ((1000000:ℕ):ℝ)/1000000
    rw [show ((1000000:ℕ):ℝ)/1000000 = 1 by norm_num]
    exact exp_le_one_iff.mpr (by linarith only [sq_nonneg (max 0 (√D-(Z:ℝ)/100))])
  | cons s ss ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h₂
    rw [List.map_cons,look]
    cases hb : Nat.ble (100*s^2) G with
    | false => exact ih h₂.2
    | true =>
      rw [Bool.cond_true]
      have hs : 100*(s:ℝ)^2 ≤ G := by exact_mod_cast Nat.le_of_ble_eq_true hb
      have hr : (s:ℝ)/100 ≤ √D := by
        apply le_sqrt_of_sq_le
        rw [div_pow]
        linarith only [hs,hG]
      have hz : ((s-Z:ℕ):ℝ) = (s:ℝ)-Z := Nat.cast_sub h₂.1
      let u := upperExp (100000000*((s-Z:ℕ):ℤ)^2)
      have he := upperExp_valid (D := 100000000*((s-Z:ℕ):ℤ)^2) (by positivity)
      have hx : exp (-(pico (100000000*((s-Z:ℕ):ℤ)^2))/2) = bell (((s:ℝ)-Z)/100) := by
        unfold bell pico
        push_cast
        rw [hz]
        congr 1
        ring
      rw [hx] at he
      have hle : bell (max 0 (√D-(Z:ℝ)/100)) ≤ bell (((s:ℝ)-Z)/100) := by
        apply bell_anti (by rw [← hz]; positivity)
        apply le_max_of_le_right
        linarith only [hr]
      refine hle.trans (he.trans ?_)
      have hu : (u:ℝ)/(1000000:ℤ) ≤ ceilQ u 1000000 := ceilQ_valid u (by norm_num)
      have hn : (ceilQ u 1000000 : ℝ) ≤ ((u/1000000+1).toNat : ℝ) := by
        exact_mod_cast Int.self_le_toNat (u/1000000+1)
      push_cast at hu
      change (u:ℝ)/1000000000000 ≤ _
      linarith only [hu.trans hn]

def arcs (l : List (ℕ × ℕ)) (ms : List ℕ) : ℕ → Cells → ℕ
  | _, [] => 0
  | lo, c::cs => (c.1-lo)*look l (toll ms c.2) + arcs l ms c.1 cs

/-- Skip the cells inside the inner range hi²d ≤ X. -/
def arcsFrom (l : List (ℕ × ℕ)) (ms : List ℕ) (d X : ℕ) : ℕ → Cells → ℕ
  | _, [] => 0
  | lo, c::cs => bif Nat.ble (c.1*c.1*d) X then arcsFrom l ms d X c.1 cs else
      (c.1-lo)*look l (toll ms c.2) + arcs l ms c.1 cs

variable {l : List (ℕ × ℕ)} {ms : List ℕ} {f : ℝ → ℝ}

/-- A function controlled by the squared distance of the block. -/
def Tolled (k : Fin n → ℤ) (l : List (ℕ × ℕ)) (f : ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (G : ℕ), (G:ℝ)/1000000 ≤ distanceSq (t • vec k) → f t ≤ (look l G : ℝ)/1000000

lemma arcs_bound (hw : Matches w (groupsOf 1 ms)) (hf : Continuous f)
    (ht : Tolled (block w) l f) {lo : ℕ} {cs : Cells} (hc : cellsOk lo cs = true) :
    (∫ t in min (micro lo) (π/2)..π/2, f t) ≤ (arcs l ms lo cs : ℝ)/1000000000000 := by
  induction cs generalizing lo with
  | nil =>
    have h : 1570797 ≤ lo := of_decide_eq_true hc
    have h' : (1570797:ℝ) ≤ lo := by exact_mod_cast h
    have hp : π/2 ≤ micro lo := by unfold micro; push_cast; linarith only [h',pi_lt_d6]
    rw [min_eq_right hp,integral_same]
    simp [arcs]
  | cons c cs ih =>
    obtain ⟨hi,gs⟩ := c
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hle,rfl⟩ := of_decide_eq_true h₁
    have hle' : (lo:ℝ) ≤ hi := by exact_mod_cast hle
    have hm : micro lo ≤ micro hi := by unfold micro; push_cast; linarith only [hle']
    let e := (look l (toll ms (costs lo hi)) : ℝ)/1000000
    have hh : (∫ t in min (micro lo) (π/2)..min (micro hi) (π/2), f t) ≤
        ((hi:ℝ)-lo)/1000000*e := by
      have he : 0 ≤ ((hi:ℝ)-lo)/1000000*e :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hle') (by norm_num)) (by unfold e; positivity)
      rcases le_total (π/2) (micro lo) with h|h
      · rw [min_eq_right h,min_eq_right (h.trans hm),integral_same]
        exact he
      rw [min_eq_left h]
      have hab : micro lo ≤ min (micro hi) (π/2) := le_min hm h
      refine (integral_mono_on hab (hf.intervalIntegrable _ _)
        (intervalIntegrable_const (c := e)) fun t hx =>
          ht t _ (toll_valid hw hx.1 (hx.2.trans (min_le_left _ _)))).trans ?_
      rw [integral_const,smul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by unfold e; positivity)
      have h₃ := min_le_left (micro hi) (π/2)
      unfold micro at *
      push_cast at *
      linarith only [h₃]
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable _ (min (micro hi) (π/2)))
      (hf.intervalIntegrable _ _)]
    refine (add_le_add hh (ih h₂)).trans_eq ?_
    unfold e
    rw [arcs]
    push_cast [Nat.cast_sub hle]
    ring

lemma start_sq {hi d X : ℕ} (hh : hi*hi*d ≤ X) :
    (min (micro hi) (π/2))^2*d*1000000000000 ≤ X := by
  have h₁ : (hi:ℝ)*hi*d ≤ X := by exact_mod_cast hh
  have h₀ : 0 ≤ min (micro hi) (π/2) := le_min (by unfold micro; positivity) (by positivity)
  have h₂ := pow_le_pow_left₀ h₀ (min_le_left _ _) 2
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ d*1000000000000 by positivity)
  have h₄ : (micro hi)^2*(d*1000000000000) = (hi:ℝ)*hi*d := by
    unfold micro
    push_cast
    ring
  linarith only [h₁,h₃,h₄]

lemma arcsFrom_bound (hw : Matches w (groupsOf 1 ms)) (hf : Continuous f)
    (ht : Tolled (block w) l f) {lo d X : ℕ} {cs : Cells} (hc : cellsOk lo cs = true)
    (hd : lo*lo*d ≤ X) : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ ≤ π/2 ∧ t₀^2*d*1000000000000 ≤ X ∧
      (∫ t in t₀..π/2, f t) ≤ (arcsFrom l ms d X lo cs : ℝ)/1000000000000 := by
  have hs (hi : ℕ) : 0 ≤ min (micro hi) (π/2) :=
    le_min (by unfold micro; positivity) (by positivity)
  induction cs generalizing lo with
  | nil =>
    have h := start_sq hd
    have he := arcs_bound (ms := ms) hw hf ht hc
    rw [arcs] at he
    rw [arcsFrom]
    exact ⟨min (micro lo) (π/2),hs lo,min_le_right _ _,h,he⟩
  | cons c cs ih =>
    rw [arcsFrom]
    cases hb : Nat.ble (c.1*c.1*d) X with
    | true =>
      rw [Bool.cond_true]
      exact ih (Bool.and_eq_true_iff.mp hc).2 (Nat.le_of_ble_eq_true hb)
    | false =>
      rw [Bool.cond_false]
      have h := start_sq hd
      have he := arcs_bound (ms := ms) hw hf ht hc
      rw [arcs] at he
      exact ⟨min (micro lo) (π/2),hs lo,min_le_right _ _,h,he⟩

end
end Halfspace.Two.Test.Full
