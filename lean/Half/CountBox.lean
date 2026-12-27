import Half.CountInterval

/-! # Enclosures and exact endpoints for the mixed tie ratio -/
namespace Halfspace.Two.Count.Box
noncomputable section
variable {m : ℕ}

lemma exact_x (he : Even m) (hm : 8 ≤ m) (n : ℕ) :
    ratio (n+1) m = x (m/2) (n+1) (u (m/2) (n+1)) := by
  have hM : 4 ≤ (m:ℝ)/2 := by
    have : (8:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  induction n with
  | zero =>
    rw [ratio_one (by omega) he,u,Nat.cast_zero,zero_add]
    have hd := den_pos hM (by norm_num : (1:ℝ) ≤ 1) le_rfl
    have hn : 0 < m := by omega
    rw [x,div_eq_div_iff (by positivity) hd.ne']
    unfold den
    ring
  | succ n ih =>
    rw [ratio_step n (by omega) he,ih,u]
    push_cast
    have hs := step hM (show (2:ℝ) ≤ n+2 by linarith) (bounded hM (n+1))
    rw [show (n:ℝ)+2-1=n+1 by ring] at hs
    rwa [show (n:ℝ)+1+1=n+2 by ring]

def endpt (M h y : ℝ) := x M h (f M h (f M (h-1) y))

lemma enclosure (he : Even m) (hm : 10 ≤ m) (n : ℕ) :
    endpt (m/2) (n+3) 0 ≤ ratio (n+3) m ∧
    ratio (n+3) m ≤ endpt (m/2) (n+3) (5/2) := by
  have hM : 5 ≤ (m:ℝ)/2 := by
    have : (10:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h4 : 4 ≤ (m:ℝ)/2 := by linarith
  have h2 : (2:ℝ) ≤ n+2 := by linarith
  have h3 : (2:ℝ) ≤ n+3 := by linarith
  have h1 : (1:ℝ) ≤ n+3 := by linarith
  have hu := bounded h4 (n+1)
  have hv := stable h4 h2 hu
  have hw := stable h4 h2 (by norm_num : (-5:ℝ)/2 ≤ 0 ∧ (0:ℝ) ≤ 5/2)
  have ht := stable h4 h2 (by norm_num : (-5:ℝ)/2 ≤ 5/2 ∧ (5:ℝ)/2 ≤ 5/2)
  rw [exact_x he (by omega) (n+2),u,u,endpt,endpt]
  push_cast
  rw [show (n:ℝ)+3-1=n+2 by ring,show (n:ℝ)+2+1=n+3 by ring,
      show (n:ℝ)+1+2=n+3 by ring]
  constructor
  · exact decr h4 h1 (anti h4 h3 (anti h4 h2 (positive hM _) hu.2) hw.2)
      (stable h4 h3 hv).2
  · exact decr h4 h1 (anti h4 h3 (anti h4 h2 hu.2 le_rfl) hv.2)
      (stable h4 h3 ht).2

lemma three (he : Even m) (hm : 8 ≤ m) :
    ratio 3 m = endpt (m/2) 3 (5/2) := by
  rw [exact_x he hm 2,endpt,u,u,u]
  norm_num

lemma two (he : Even m) (hm : 2 ≤ m) :
    let M := (m:ℝ)/2
    ratio 2 m = (M-1)/(M^2+M+1) := by
  dsimp only
  rw [ratio_step 0 hm he,ratio_one hm he]
  have hn : 0 < m := by omega
  norm_num
  field_simp

lemma alternate (n : ℕ) :
    u 4 (2*n+1) = 5/2 ∧ u 4 (2*n+2) = -5/2 := by
  induction n with
  | zero => norm_num [u,f]
  | succ n ih =>
    rw [show 2*(n+1)+2=2*n+2+2 by omega,u,
      show 2*(n+1)+1=2*n+1+2 by omega,u,ih.2]
    have hj : f 4 (↑(2*n+1:ℕ)+2) (-5/2) = 5/2 := by
      rw [f,div_eq_iff (fd (by norm_num) (by linarith) (by norm_num)).ne']
      ring
    rw [hj]
    refine ⟨rfl,?_⟩
    rw [f,div_eq_iff (fd (by norm_num) (by linarith) (by norm_num)).ne']
    ring

lemma four (n : ℕ) :
    ratio (2*n+1) 8 = x 4 (2*(n:ℝ)+1) (5/2) ∧
    ratio (2*n+2) 8 = x 4 (2*(n:ℝ)+2) (-5/2) := by
  rw [exact_x (by decide) (by decide) (2*n),exact_x (by decide) (by decide) (2*n+1)]
  norm_num [show (8:ℝ)/2=4 by norm_num,alternate n |>.1,alternate n |>.2]
  ring_nf

lemma six (n : ℕ) :
    ratio (2*n+1) 6 = (8*n+10)/(32*(n:ℝ)^2+76*n+30) ∧
    ratio (2*n+2) 6 = 2/(8*(n:ℝ)+13) := by
  induction n with
  | zero =>
    rw [ratio_one (by decide) (by decide),two (by decide) (by decide)]
    norm_num
  | succ n ih =>
    have ht : ratio (2*(n+1)+1) 6 =
        (8*(↑(n+1:ℕ):ℝ)+10)/(32*(↑(n+1:ℕ):ℝ)^2+76*(↑(n+1:ℕ):ℝ)+30) := by
      rw [show 2*(n+1)+1=2*n+1+2 by omega,ratio_step (2*n+1) (by decide) (by decide),ih.2]
      push_cast
      field_simp
      ring
    refine ⟨ht,?_⟩
    rw [ratio_step (2*(n+1)) (by decide) (by decide),ht]
    push_cast
    field_simp
    ring

end
end Halfspace.Two.Count.Box
