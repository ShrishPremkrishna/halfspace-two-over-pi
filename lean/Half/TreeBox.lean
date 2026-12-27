import Half.TreeProduct

/-! # Ordered cuts of a box, including exposure of the next coordinate

Position 0 means a new coordinate. A positive position uses one-based
indexing. All bounds are closed and zero padding is only used for sums. -/
namespace Halfspace.Two.Trees

def lowerTotal : ℕ → Box → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | i+1, (x,_)::xs => x + lowerTotal i xs

def lowerChild (v : ℕ) : ℕ → Box → Box
  | _, [] => []
  | 0, (x,y)::xs => (x,min y v) :: lowerChild v 0 xs
  | i+1, xy::xs => xy :: lowerChild v i xs

def upperChild (v : ℕ) : ℕ → Box → Box
  | _, [] => []
  | 0, xs => xs
  | i+1, (x,y)::xs => (max x v,y) :: upperChild v i xs

def leftBox (xs : Box) (i v : ℕ) : Box :=
  if i = 0 then xs else lowerChild v (i-1) xs

def rightBox (xs : Box) (t i v : ℕ) : Box :=
  if i = 0 then upperChild v xs.length (xs ++ [(v,t)]) else upperChild v i xs

end Halfspace.Two.Trees

namespace Halfspace.Two.Trees
open Real Finset
open Halfspace.G (entry)
noncomputable section
variable {n o t i v j : ℕ} {a : Fin n → ℝ} {xs : Box}

lemma coord_min (x y : ℕ) : coord (min x y) = min (coord x) (coord y) := by
  unfold coord; rw [Nat.cast_min,min_div_div_right Qpos.le]
lemma coord_max (x y : ℕ) : coord (max x y) = max (coord x) (coord y) := by
  unfold coord; rw [Nat.cast_max,max_div_div_right Qpos.le]

lemma Fits.tight (hs : Fits a t o xs) (ha : Bad a) (hi : i ≤ xs.length)
    (hc : entry a (o+i) ≤ coord v) :
    Fits a (min t v) o (lowerChild v i xs) := by
  induction xs generalizing o i with
  | nil =>
    have h0 : i = 0 := by simpa using hi
    rw [h0,add_zero] at hc
    rw [lowerChild,Fits]
    intro j hj
    rw [coord_min]; exact le_min (hs j hj) ((entry_anti ha hj).trans hc)
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    cases i with
    | zero =>
      rw [add_zero] at hc
      rw [lowerChild,Fits,coord_min]
      refine ⟨hs.1,le_min hs.2.1 hc,ih hs.2.2 (Nat.zero_le _) ?_⟩
      exact (entry_anti ha (by omega : o ≤ o+1+0)).trans hc
    | succ i =>
      rw [lowerChild,Fits]
      exact ⟨hs.1,hs.2.1,ih hs.2.2 (by simpa using hi) (by rwa [show o+1+i=o+i.succ by omega])⟩

lemma Fits.raise (hs : Fits a t o xs)
    (hc : ∀ j < o+i, coord v ≤ entry a j) : Fits a t o (upperChild v i xs) := by
  induction xs generalizing o i with
  | nil => rw [upperChild]; exact hs
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    cases i with
    | zero => exact hs
    | succ i =>
      rw [Fits] at hs
      rw [upperChild,Fits,coord_max]
      exact ⟨max_le hs.1 (hc o (by omega)),hs.2.1,ih hs.2.2 (fun j hj => hc j (by omega))⟩

lemma Fits.expose (hs : Fits a t o xs) (hc : coord v ≤ entry a (o+xs.length)) :
    Fits a t o (xs ++ [(v,t)]) := by
  induction xs generalizing o with
  | nil =>
    simp only [List.length_nil,add_zero] at hc
    exact ⟨hc,hs o le_rfl,fun i hi => hs i (by omega)⟩
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    rw [List.length_cons] at hc
    exact ⟨hs.1,hs.2.1,ih hs.2.2 (by rwa [show o+1+xs.length = o+(xs.length+1) by omega])⟩

lemma Fits.cut (hs : Fits a t 0 xs) (ha : Bad a) (hi : i ≤ xs.length) (v : ℕ) :
    Fits a (min t v) 0 (leftBox xs i v) ∨ Fits a t 0 (rightBox xs t i v) := by
  cases i with
  | zero =>
    rcases le_total (entry a (0+xs.length)) (coord v) with hc | hc
    · have hh := hs.tight ha le_rfl hc
      have he (ys : Box) : lowerChild v ys.length ys = ys := by
        induction ys with
        | nil => rfl
        | cons p ps ih => rw [List.length_cons,lowerChild,ih]
      rw [he] at hh
      exact Or.inl hh
    · exact Or.inr ((hs.expose hc).raise (i := xs.length)
        (fun j hj => hc.trans (entry_anti ha hj.le)))
  | succ i =>
    rcases le_total (entry a (0+i)) (coord v) with hc | hc
    · exact Or.inl (hs.tight ha (by omega : i ≤ xs.length) hc)
    · exact Or.inr (hs.raise (i := i+1) (fun j hj => hc.trans (entry_anti ha (by omega))))

lemma Fits.consistent (hs : Fits a t o xs) : xs.any (fun p => decide (p.2 < p.1)) = false := by
  induction xs generalizing o with
  | nil => rfl
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    have hh := hs.1.trans hs.2.1
    rw [coord,coord,div_le_div_iff_of_pos_right Qpos,Nat.cast_le] at hh
    simp [ih hs.2.2,not_lt.mpr hh]

lemma Fits.energy_lower (hs : Fits a t o xs) (hn : o+xs.length ≤ n) :
    (lowerSq xs:ℝ)/(Q:ℝ)^2 ≤ energy a o := by
  induction xs generalizing o with
  | nil => rw [lowerSq,Nat.cast_zero,zero_div]; exact sum_nonneg fun _ _ => sq_nonneg _
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [Fits] at hs
    rw [List.length_cons] at hn
    have he : energy a o = entry a o ^ 2 + energy a (o+1) := sum_eq_sum_Ico_succ_bot (by omega) _
    rw [lowerSq,Nat.cast_add,Nat.cast_pow,add_div,he,← div_pow]
    exact add_le_add (pow_le_pow_left₀ (coord_nn _) hs.1 2) (ih hs.2.2 (by omega))

lemma Fits.lower (hs : Fits a t o xs) (ha : Bad a) (l : ℕ) :
    coord (lowerTotal l xs) ≤ ∑ i ∈ range l, entry a (o+i) := by
  induction l generalizing o xs with
  | zero => simp [lowerTotal,coord]
  | succ l ih =>
    cases xs with
    | nil =>
      rw [lowerTotal,coord,Nat.cast_zero,zero_div]
      exact sum_nonneg fun _ _ => entry_nn ha _
    | cons xy xs =>
      obtain ⟨x,y⟩ := xy
      rw [Fits] at hs
      have hh := add_le_add hs.1 (ih hs.2.2)
      rw [sum_range_succ',lowerTotal,coord,Nat.cast_add,add_div,add_comm _ (entry a (o+0))]
      simpa only [coord,add_zero,add_assoc,add_comm 1] using hh

/-- In high boxes the fourth-moment cut is off. -/
def Safe (xs : Box) (t : ℕ) (cut : Bool := true) : Prop :=
  ∀ {n : ℕ} (a : Fin n → ℝ), Bad a → (cut = true → (0.33 : ℝ)^2 ≤ ∑ i, a i^4) →
    xs.length ≤ n → Fits a t 0 xs → False

lemma lower_length (v i : ℕ) (xs : Box) : (lowerChild v i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [lowerChild]
  | cons p xs ih => obtain ⟨x,y⟩ := p; cases i <;> simp [lowerChild,ih]

lemma upper_length (v i : ℕ) (xs : Box) : (upperChild v i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [upperChild]
  | cons p xs ih => obtain ⟨x,y⟩ := p; cases i <;> simp [upperChild,ih]

lemma join_safe {cut : Bool} (i v : ℕ) (hi : i ≤ xs.length)
    (hl : Safe (leftBox xs i v) (min t v) cut) (hr : Safe (rightBox xs t i v) t cut) :
    Safe xs t cut := by
  intro n a ha hm hn hs
  by_cases he : i = 0 ∧ xs.length = n
  · obtain ⟨rfl, rfl⟩ := he
    apply hl a ha hm (by simp [leftBox])
    have hc : entry a (0 + xs.length) ≤ coord v := by simp [entry,coord_nn]
    have hh := hs.tight ha le_rfl hc
    have eq (ys : Box) : lowerChild v ys.length ys = ys := by
      induction ys with
      | nil => rfl
      | cons p ps ih => rw [List.length_cons,lowerChild,ih]
    rwa [eq] at hh
  rcases hs.cut ha hi v with h | h
  · apply hl a ha hm _ h
    simp only [leftBox]; split <;> simpa [lower_length] using hn
  · apply hr a ha hm _ h
    simp only [rightBox]; split <;> simp only [upper_length,List.length_append,List.length_cons,
      List.length_nil] <;> omega

end
end Halfspace.Two.Trees
