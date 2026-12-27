import Half.MatrixRat

/-! # The finite cases with at least three twos -/
namespace Halfspace.Two.Form

/-- The six upper quadrants, in M and h. -/
def far (M h : ℕ) : Bool :=
  [(5,12),(7,10),(10,8),(12,6),(16,5),(30,4)].any fun q => q.1 ≤ M && q.2 ≤ h

def cellTest (h M : ℕ) : Bool :=
  if h=3 ∧ M ≤ 5 then (input h (2*M)).split (169/400) else (input h (2*M)).full

def block (h l u : ℕ) : Bool :=
  (List.range (u-l)).all fun j => far (l+j) h || cellTest h (l+j)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem three₁ : block 3 3 20 = true := by decide +kernel
theorem three₂ : block 3 20 45 = true := by decide +kernel
theorem three₃ : block 3 45 80 = true := by decide +kernel
theorem four₁ : block 4 3 30 = true := by decide +kernel
theorem rest₁ : ((List.range 5).all fun j => block (5+j) 3 16) = true := by decide +kernel
theorem rest₂ : ((List.range 15).all fun j => block (10+j) 3 10) = true := by decide +kernel

lemma block_mem {h l u M : ℕ} (hb : block h l u = true) (hl : l ≤ M) (hu : M < u)
    (hf : far M h = false) : cellTest h M = true := by
  have ht := List.all_eq_true.mp hb (M-l) (List.mem_range.mpr (by omega))
  rwa [show l+(M-l)=M by omega,hf,Bool.false_or] at ht

lemma range_mem {n k : ℕ} {f : ℕ → Bool} (ha : (List.range n).all f = true) (hk : k < n) :
    f k = true := List.all_eq_true.mp ha k (List.mem_range.mpr hk)

lemma covered {h M : ℕ} (hh : 3 ≤ h) (hh' : h < 25) (hM : 3 ≤ M) (hM' : M < 80)
    (hf : far M h = false) : cellTest h M = true := by
  have hq := hf
  simp only [far,List.any_eq_false,List.mem_cons,List.not_mem_nil,or_false,
    Bool.and_eq_true,decide_eq_true_eq] at hq
  have h1 := hq (5,12) (by simp)
  have h2 := hq (7,10) (by simp)
  have h3 := hq (10,8) (by simp)
  have h4 := hq (12,6) (by simp)
  have h5 := hq (16,5) (by simp)
  have h6 := hq (30,4) (by simp)
  dsimp only at h1 h2 h3 h4 h5 h6
  rcases (show h=3 ∨ h=4 ∨ 5 ≤ h by omega) with rfl | rfl | h5'
  · rcases (show M < 20 ∨ (20 ≤ M ∧ M < 45) ∨ 45 ≤ M by omega) with ht | ht | ht
    · exact block_mem three₁ hM ht hf
    · exact block_mem three₂ ht.1 ht.2 hf
    · exact block_mem three₃ ht hM' hf
  · exact block_mem four₁ hM (by omega) hf
  rcases (show h < 10 ∨ 10 ≤ h by omega) with ht | ht
  · have hr := range_mem rest₁ (show h-5 < 5 by omega)
    rw [show 5+(h-5)=h by omega] at hr
    exact block_mem hr hM (by omega) hf
  · have hr := range_mem rest₂ (show h-10 < 15 by omega)
    rw [show 10+(h-10)=h by omega] at hr
    exact block_mem hr hM (by omega) hf

theorem finite_win {h m : ℕ} (hh : 3 ≤ h) (hh' : h < 25) (hm : 6 ≤ m) (hm' : m < 160)
    (he : Even m) (hf : far (m/2) h = false) {r : ℝ} (hr : r ≤ 0.7) : MixedAt h m r := by
  have h2 : 2*(m/2) = m := Nat.mul_div_cancel' he.two_dvd
  have hc := covered hh hh' (show 3 ≤ m/2 by omega) (by omega) hf
  rw [cellTest,h2] at hc
  intro q
  split_ifs at hc
  · exact split_win (by omega) (by omega) he hr (by norm_num) (by norm_num) hc
  · exact full_win (by omega) (by omega) he hr hc

end Halfspace.Two.Form
