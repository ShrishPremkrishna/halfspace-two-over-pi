import Half.CountDelete
import Half.TwoLights

/-! # The heavy sum on ties is a positive mixture of fair walks

Use the dual formulation. A function nonnegative in expectation on
every admissible walk is nonnegative in expectation on the tie slice. -/
namespace Halfspace.Two.Count
open G
noncomputable section

def walk (t : ℕ) (f : ℝ → ℝ) := Ex fun x : Cube t => f (total x)

lemma walk_zero (f : ℝ → ℝ) : walk 0 f = f 0 := by
  simp [walk,ex_empty,total,lin]

lemma walk_step (t : ℕ) (f : ℝ → ℝ) : walk (t+1) f = walk t (shift f) := by
  rw [walk,Ex_succ,walk]
  apply Ex_congr
  intro x
  simp only [total,lin_cons,sg,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_neg_one,Fin.tail_def,shift]

def Admissible (h m t : ℕ) : Prop := ∃ k l : ℕ, h = k+k+t ∧ m = l+l+(t+t)

lemma leaf {h m : ℕ} (he : Even m) (hz : h = 0 ∨ m = 0) (f : ℝ → ℝ)
    (hw : ∀ t, Admissible h m t → 0 ≤ walk t f) : 0 ≤ onTie h m f := by
  apply Ex_nonneg
  intro x
  apply Ex_nonneg
  intro y
  simp only [lift,zeroAt]
  split_ifs with hv
  · have hx : total x = 0 := by
      rcases hz with h0|m0
      · subst h; simp [total,lin]
      · subst m
        have : total y = 0 := by simp [total,lin]
        linarith
    have hh : Even h := by
      rcases Nat.even_or_odd h with he'|ho
      · exact he'
      · have hl := Lights.odd_gap ho x
        rw [hx,abs_zero] at hl
        linarith
    obtain ⟨k,hk⟩ := hh
    obtain ⟨l,hl⟩ := he
    have hn := hw 0 ⟨k,l,by omega,by omega⟩
    rwa [hx,mul_one,← walk_zero f]
  · simp

lemma single {m : ℕ} (he : Even m) (hm : 2 ≤ m) (f : ℝ → ℝ)
    (hw : ∀ t, Admissible 1 m t → 0 ≤ walk t f) : 0 ≤ onTie 1 m f := by
  obtain ⟨l,hl⟩ := he
  have hn := hw 1 ⟨0,l-1,by decide,by omega⟩
  rw [walk_step,walk_zero,shift,add_zero,add_zero] at hn
  have hr := reflect (h := 1) (m := m) (fun x y => f x*lift zeroAt x y)
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 2)
  rw [mul_two,onTie]
  nth_rw 1 [← hr]
  rw [← add]
  apply Ex_nonneg
  intro x
  apply Ex_nonneg
  intro y
  have heq : lift zeroAt (-total x) (-total y) = lift zeroAt (total x) (total y) := by
    unfold lift zeroAt
    simp only [show 2*(-total x)+ -total y = -(2*total x+total y) by ring,neg_eq_zero]
  dsimp only
  rw [heq,← add_mul]
  apply mul_nonneg
  · have hx : total x = 1 ∨ total x = -1 := by
      cases h : x 0 <;> simp [total,lin,sg,h]
    rcases hx with h|h <;> rw [h] <;> norm_num <;> linarith
  · unfold lift zeroAt; split <;> norm_num

theorem walk_test {h m : ℕ} (he : Even m) (f : ℝ → ℝ)
    (hw : ∀ t, Admissible h m t → 0 ≤ walk t f) : 0 ≤ onTie h m f := by
  induction h using Nat.twoStepInduction generalizing m f with
  | zero => exact leaf he (.inl rfl) f hw
  | one =>
    by_cases hz : m = 0
    · exact leaf he (.inr hz) f hw
    exact single he (by obtain ⟨k,hk⟩ := he; omega) f hw
  | more h ih jh =>
    by_cases hz : m = 0
    · exact leaf he (.inr hz) f hw
    obtain ⟨m,rfl⟩ : ∃ n, m = n+2 := by obtain ⟨k,hk⟩ := he; exact ⟨m-2,by omega⟩
    have he' : Even m := by obtain ⟨k,hk⟩ := he; exact ⟨k-1,by omega⟩
    have hp := ih he f fun t ⟨k,l,hk,hl⟩ => hw t ⟨k+1,l,by omega,hl⟩
    have ht := jh he' (shift f) fun t ⟨k,l,hk,hl⟩ => by
      rw [← walk_step]
      exact hw (t+1) ⟨k,l,by omega,by omega⟩
    have hd := deletion h m f
    dsimp only at hd
    have h₁ : 0 < (h:ℝ)+2+(m+2)-1 := by linarith
    have h₂ : 0 < (h:ℝ)+2-1 := by linarith
    have h₃ : 0 < (m:ℝ)+2-1 := by linarith
    have h₄ : 0 ≤ (m:ℝ)+2-2 := by linarith
    exact nonneg_of_mul_nonneg_right (le_trans (by positivity) hd.ge) (by positivity)

end
end Halfspace.Two.Count
