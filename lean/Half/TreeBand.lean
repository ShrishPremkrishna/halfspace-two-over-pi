import Half.TreeExcess

/-! # Checking a table of even shells

At each frequency the table stores a lower bound common to all large
listed shells, a second one allowing small shells with large entries,
and the exceptions among small shells of ones and twos. -/
namespace Halfspace.Two.Trees
open Real Finset
open Halfspace.G (entry headSum score)
noncomputable section

abbrev OptionCost := ℕ × ℕ × ℕ
abbrev Shell := ℕ × List OptionCost
abbrev Band := Shell × ℕ

def cap (d r : ℕ) := Nat.sqrt (d^2 * Q^2 * 1000000 / (1000000*d + r^2)) + 1
lemma cap_ok {d : ℕ} (hd : 0 < d) (r : ℕ) : capOK d r (cap d r) = true := by
  rw [capOK,decide_eq_true_eq,cap]
  exact ⟨Nat.succ_pos _,((Nat.div_lt_iff_lt_mul (by positivity : 0 < 1000000*d+r^2)).mp
    (Nat.lt_succ_sqrt' _)).le⟩

def gap (j d c : ℕ) := Q * (j^2 + d*25) - 10*j*c
def delta (j h k c : ℕ) := gap j (4*h+k) c

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | s+1 => f s && every f s

lemma every_ok {f : ℕ → Bool} {s i : ℕ} (h : every f s = true) (hi : i < s) : f i = true := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ s by omega) with rfl | he
    · exact h.1
    · exact ih h.2 he

def accept (s : Shell) (h k v : ℕ) :=
  decide (s.1 ≤ v) || s.2.any (fun p => decide (p.1 = h) && decide (p.2.1 = k) && decide (p.2.2 ≤ v))

def checkPair (j : ℕ) (s : Band) (h p : ℕ) : Bool :=
  let d := 4*h+2*p
  decide (d = 0) || accept s.1 h (2*p) (gap j d (cap d (pairRad h (2*p))))

def checkHead (j : ℕ) (s : Band) (h : ℕ) := every (checkPair j s h) ((40-4*h)/2+1)

def checkMass (j : ℕ) (s : Band) (p : ℕ) : Bool :=
  let d := 2*(p+1)
  decide ((if d ≤ 40 then s.2 else s.1.1) ≤ gap j d (cap d 700))

def checkBand (j : ℕ) (s : Band) : Bool :=
  decide (s.2 ≤ s.1.1 ∧ s.1.1 ≤ 100*Q) && every (checkHead j s) 11 &&
  every (checkMass j s) 242

def TableOK (table : ℕ → Band) := ∀ j ≤ 100, checkBand j (table j) = true

def upperTotal (t : ℕ) : ℕ → Box → ℕ
  | 0, _ => 0
  | l+1, [] => (l+1)*t
  | l+1, (_,y)::xs => y + upperTotal t l xs

def evalOptions (xs : Box) (t j base : ℕ) : List OptionCost → ℕ
  | [] => base
  | (h,k,v)::ys => min (max v (delta j h k (upperTotal t h xs + upperTotal t (h+k) xs)))
      (evalOptions xs t j base ys)

def evalShell (xs : Box) (t j : ℕ) (s : Shell) := evalOptions xs t j s.1 s.2

lemma eval_base (xs : Box) (t j : ℕ) (s : Shell) : evalShell xs t j s ≤ s.1 := by
  obtain ⟨b,opts⟩ := s
  change evalOptions xs t j b opts ≤ b
  induction opts with
  | nil => exact le_rfl
  | cons p ps ih => obtain ⟨h,k,v⟩ := p; rw [evalOptions]; exact (min_le_right _ _).trans ih

lemma eval_mem {xs : Box} {t j h k v base : ℕ} {opts : List OptionCost} (hp : (h,k,v) ∈ opts) :
    evalOptions xs t j base opts ≤ max v (delta j h k (upperTotal t h xs + upperTotal t (h+k) xs)) := by
  induction opts with
  | nil => simp at hp
  | cons p ps ih =>
    rcases List.mem_cons.mp hp with rfl | hh
    · rw [evalOptions]; exact min_le_left _ _
    · obtain ⟨_,_,_⟩ := p; rw [evalOptions]; exact (min_le_right _ _).trans (ih hh)

variable {n o t j h k : ℕ} {a : Fin n → ℝ} {xs : Box} {s : Band}

lemma Fits.upper (hs : Fits a t o xs) (l : ℕ) :
    ∑ i ∈ range l, entry a (o+i) ≤ coord (upperTotal t l xs) := by
  induction l generalizing o xs with
  | zero => simp [upperTotal,coord]
  | succ l ih =>
    cases xs with
    | nil =>
      rw [Fits] at hs
      refine (sum_le_sum (fun i _ => hs (o+i) (by omega))).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul,upperTotal,coord,coord,Nat.cast_mul,mul_div_assoc]
    | cons xy xs =>
      obtain ⟨x,y⟩ := xy
      rw [Fits] at hs
      have hh := add_le_add hs.2.1 (ih hs.2.2)
      rw [sum_range_succ',upperTotal,coord,Nat.cast_add,add_div,add_comm]
      simpa only [coord,add_zero,add_assoc,add_comm 1] using hh

lemma Fits.score_le (hs : Fits a t 0 xs) (h k : ℕ) :
    score a h k ≤ coord (upperTotal t h xs + upperTotal t (h+k) xs) := by
  simpa only [score,headSum,zero_add,coord,Nat.cast_add,add_div] using
    add_le_add (hs.upper h) (hs.upper (h+k))


lemma gap_bound {v : Fin n → ℤ} (ha : Bad a) {d c : ℕ} (hm : mass v = d)
    (hc : dot a (vec v) ≤ coord c) (j : ℕ) :
    (gap j d c:ℝ)/(↑(Q*25:ℕ)) ≤ (z j)^2 + mass v - 2*z j*dot a (vec v) := by
  unfold gap
  rcases le_total (10*j*c) (Q*(j^2+d*25)) with hl | hl
  · rw [Nat.cast_sub hl,hm]
    unfold coord Q at hc
    unfold z Q
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) j)]
  · rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero,zero_div]
    have hq := Sel.score_sq ha.unit v
    unfold Sel.score at hq
    linarith only [sq_nonneg (z j-dot a (vec v)),hq]

set_option maxRecDepth 8192 in
lemma small_eval (ha : Bad a) (hs : Fits a t 0 xs) (hn : h+k ≤ n)
    (hd : 0 < 4*h+k) (hu : 4*h+k ≤ 40) (he : k%2 = 0)
    (hc : checkBand j s = true) :
    (evalShell xs t j s.1:ℝ)/(↑(Q*25:ℕ)) ≤
      (z j)^2 + mass (pair n h k) - 2*z j*dot a (vec (pair n h k)) := by
  rw [checkBand,Bool.and_eq_true,Bool.and_eq_true] at hc
  have h₁ := every_ok (f := checkHead j s) (s := 11) hc.1.2 (by omega : h < 11)
  have hh := every_ok (f := checkPair j s h) (s := (40-4*h)/2+1) h₁
    (show k/2 < (40-4*h)/2+1 by omega)
  simp only [checkPair,show 2*(k/2)=k by omega,decide_eq_false hd.ne',Bool.false_or] at hh
  have hm : mass (pair n h k) = ((4*h+k:ℕ):ℝ) := by rw [pair_mass hn]; push_cast; rfl
  have hx := ha.pair_lt hn he hd (by omega) (cap_ok hd (pairRad h k))
  rw [← G.Cert.dot_block a hn,← vec_pair] at hx
  have hb := gap_bound ha hm hx.le j
  have hy := hs.score_le h k
  rw [← G.Cert.dot_block a hn,← vec_pair] at hy
  have hb' := gap_bound ha hm hy j
  rw [accept,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hh
  rcases hh with hl|⟨⟨u,l,v⟩,hv,hp⟩
  · exact le_trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((eval_base xs t j s.1).trans hl)) (by positivity)) hb
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
    obtain ⟨⟨rfl,rfl⟩,hle⟩ := hp
    have hi := eval_mem (xs := xs) (t := t) (j := j) (base := s.1.1) hv
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)) ?_
    rw [Nat.cast_max,← max_div_div_right (by positivity : (0:ℝ) ≤ ↑(Q*25:ℕ))]
    exact max_le ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)).trans hb) hb'

end
end Halfspace.Two.Trees
