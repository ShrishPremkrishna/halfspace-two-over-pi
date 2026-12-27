import Half.SelCorr

/-! # From the moment codes to the real exponent -/

namespace Halfspace.Two.Sel.Middle
open Real Finset
noncomputable section

lemma residual_unit (b v : ℕ) :
    max (((b:ℝ)/1000)^2-((v:ℝ)/A)^2) 0 = ((b^2*A-v^2:ℕ):ℝ)/(A:ℝ)^2 := by
  rw [cast_cut,← max_div_div_right (sq_nonneg (A:ℝ)),zero_div]
  push_cast
  congr 1
  norm_num [A]
  ring

lemma moment_scale (h b k : ℕ) (hv : (max h b)^2 < A) :
    let v := (max h b)^2
    (moment h b (k+2):ℝ)/E ≤ ((v:ℝ)/A)^(k+2) +
      (max (((b:ℝ)/1000)^2-((v:ℝ)/A)^2) 0)^(k+1)/(1-(v:ℝ)/A)^k := by
  have he := epos
  have hp := apos
  let v := (max h b)^2
  have h₀ : v ≤ A := hv.le
  have h₁ : (v:ℝ) < A := by exact_mod_cast hv
  have h₂ := sub_pos.mpr h₁
  change (((E*(v^(k+2)*(A-v)^(k+2-2)+(b^2*A-v^2)^(k+2-1))/
    (A^(k+2)*(A-v)^(k+2-2)):ℕ):ℝ)/E) ≤ ((v:ℝ)/A)^(k+2) +
      (max (((b:ℝ)/1000)^2-((v:ℝ)/A)^2) 0)^(k+1)/(1-(v:ℝ)/A)^k
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans_eq ?_
  simp only [Nat.add_sub_cancel,show k+2-1 = k+1 by omega,Nat.cast_mul,Nat.cast_add,
    Nat.cast_pow,Nat.cast_sub h₀,residual_unit]
  rw [show 1-(v:ℝ)/A = (A-(v:ℝ))/A by field_simp, div_pow,div_pow,div_pow,
    pow_add (A:ℝ) k 2,pow_succ ((A:ℝ)^2),← pow_mul (A:ℝ) 2 k,mul_comm 2 k,pow_mul (A:ℝ) k 2]
  field_simp

variable {n : ℕ} {a : Fin n → ℝ} {H β : ℝ}

lemma moment_code (ha : Path.Normalized a H β) {h b : ℕ} (hh : (h:ℝ)/1000 ≤ H)
    (hb : (b:ℝ)/1000 ≤ β) (hu : H ≤ 0.55) (k : ℕ) :
    (moment h b (k+2):ℝ)/E ≤ ∑ i, a i^(2*(k+2)) := by
  have hp := ha.positive.trans_le ha.bounds.2
  obtain ⟨i,hi⟩ := ha.attained
  have hm : (max h b:ℕ) < 1000 := by
    have h₁ : (h:ℝ) < 1000 := by linarith
    have h₂ : (b:ℝ) < 1000 := by linarith [ha.bounds.2]
    exact max_lt (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  have hv : (max h b)^2 < A := by exact Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0)
  refine (moment_scale h b k hv).trans ?_
  have he : (((max h b)^2:ℕ):ℝ)/A = (max ((h:ℝ)/1000) ((b:ℝ)/1000))^2 := by
    rw [Nat.cast_pow,Nat.cast_max,max_div_div_right (by norm_num : (0:ℝ) ≤ 1000),div_pow]
    norm_num [A]
  rw [he]
  have hm' := max_le hh (hb.trans ha.bounds.2)
  have h₀ : 0 ≤ max ((h:ℝ)/1000) ((b:ℝ)/1000) := by positivity
  have h₁ := pow_le_pow_left₀ h₀ hm' 2
  refine moment_lower (i := i) ha.unit (sq_nonneg _) (by nlinarith) (by rwa [hi]) ?_ ?_ k
  · rw [ha.moment]
    exact pow_le_pow_left₀ (by positivity) hb 2
  · exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2

def emul (x y : ℕ) := x*y/E

lemma emul_le {x y : ℕ} {u v : ℝ} (hx : (x:ℝ)/E ≤ u) (hy : (y:ℝ)/E ≤ v) :
    (emul x y:ℝ)/E ≤ u*v := by
  have he := epos
  have hu : 0 ≤ u := (by positivity : 0 ≤ (x:ℝ)/E).trans hx
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul hx hy (by positivity) hu))
  rw [Nat.cast_mul]
  ring

lemma extra_term {x y : ℕ} (c d : ℕ) :
    ((x*y*c/d:ℕ):ℝ)/E/E ≤ (x:ℝ)/E*((y:ℝ)/E)*c/d := by
  have he := epos
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (down_le _ _) he.le) he.le).trans_eq ?_
  push_cast
  ring

lemma extra_code (z m₆ m₈ m₁₀ m₁₂ : ℕ) :
    (extraLog z m₆ m₈ m₁₀ m₁₂:ℝ)/E ≤
      higher ((z:ℝ)/E) (m₆/E) (m₈/E) (m₁₀/E) (m₁₂/E) := by
  have he := epos
  let w := (z:ℝ)/E
  let y₂ := emul z z
  let y₃ := emul y₂ z
  let y₄ := emul y₃ z
  let y₅ := emul y₄ z
  let y₆ := emul y₅ z
  have h₁ : (z:ℝ)/E ≤ w := le_rfl
  have h₂ : (y₂:ℝ)/E ≤ w^2 := by rw [pow_two]; exact emul_le h₁ h₁
  have h₃ : (y₃:ℝ)/E ≤ w^3 := by rw [pow_succ]; exact emul_le h₂ h₁
  have h₄ : (y₄:ℝ)/E ≤ w^4 := by rw [pow_succ]; exact emul_le h₃ h₁
  have h₅ : (y₅:ℝ)/E ≤ w^5 := by rw [pow_succ]; exact emul_le h₄ h₁
  have h₆ : (y₆:ℝ)/E ≤ w^6 := by rw [pow_succ]; exact emul_le h₅ h₁
  unfold extraLog
  dsimp only
  refine (div_le_div_of_nonneg_right (down_le _ _) he.le).trans ?_
  simp only [Nat.cast_add,add_div]
  have h := add_le_add (add_le_add (add_le_add (extra_term (x := y₃) (y := m₆) 1 45)
    (extra_term (x := y₄) (y := m₈) 17 2520))
    (extra_term (x := y₅) (y := m₁₀) 31 14175))
    (extra_term (x := y₆) (y := m₁₂) 691 935550)
  simp only [mul_one,Nat.cast_one,Nat.cast_ofNat] at h
  refine h.trans ?_
  unfold higher
  gcongr

end
end Halfspace.Two.Sel.Middle
